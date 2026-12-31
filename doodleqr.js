/* Doodle QR core: builds a real QR code whose free bits are chosen so that
   marker-drawn letters and doodles land exactly on dark modules.
   Every stroke passes through dark module centres only, so the code decodes with zero errors.
   Works in the browser (window.DoodleQR) and in Node (module.exports). */
(function (root) {
  'use strict';

  /* ---------- GF(256) and Reed-Solomon ---------- */
  var EXP = new Uint8Array(512), LOG = new Uint8Array(256);
  (function () {
    var x = 1, i;
    for (i = 0; i < 255; i++) { EXP[i] = x; LOG[x] = i; x <<= 1; if (x & 256) x ^= 0x11d; }
    for (i = 255; i < 512; i++) EXP[i] = EXP[i - 255];
  })();
  function gmul(a, b) { return a && b ? EXP[LOG[a] + LOG[b]] : 0; }
  function rsGen(e) {
    var g = [1], i, j, ng;
    for (i = 0; i < e; i++) {
      ng = new Array(g.length + 1).fill(0);
      for (j = 0; j < g.length; j++) { ng[j] ^= g[j]; ng[j + 1] ^= gmul(g[j], EXP[i]); }
      g = ng;
    }
    return g;
  }
  function rsEnc(data, e, gen) {
    var rem = new Uint8Array(e), i, j, f;
    for (i = 0; i < data.length; i++) {
      f = data[i] ^ rem[0];
      rem.copyWithin(0, 1); rem[e - 1] = 0;
      if (f) for (j = 0; j < e; j++) rem[j] ^= gmul(gen[j + 1], f);
    }
    return rem;
  }

  /* ---------- QR tables (error level L, equal-size blocks) ---------- */
  var VERS = {
    5: { k: 108, e: 26, b: 1, al: [6, 30] },
    6: { k: 68, e: 18, b: 2, al: [6, 34] },
    7: { k: 78, e: 20, b: 2, al: [6, 22, 38] },
    8: { k: 97, e: 24, b: 2, al: [6, 24, 42] },
    9: { k: 116, e: 30, b: 2, al: [6, 26, 46] }
  };
  var K_DATA = 0, K_FINDER = 1, K_ALIGN = 2, K_TIMING = 3, K_FORMAT = 4;

  function maskAt(m, r, c) {
    switch (m) {
      case 0: return (r + c) % 2 === 0;
      case 1: return r % 2 === 0;
      case 2: return c % 3 === 0;
      case 3: return (r + c) % 3 === 0;
      case 4: return (Math.floor(c / 3) + Math.floor(r / 2)) % 2 === 0;
      case 5: return (r * c) % 2 + (r * c) % 3 === 0;
      case 6: return ((r * c) % 2 + (r * c) % 3) % 2 === 0;
      default: return ((r + c) % 2 + (r * c) % 3) % 2 === 0;
    }
  }

  function buildMatrix(v, mask) {
    var n = 17 + 4 * v, fn = new Int8Array(n * n).fill(-1), kind = new Uint8Array(n * n), i;
    function set(r, c, val, k) {
      if (r < 0 || c < 0 || r >= n || c >= n) return;
      fn[r * n + c] = val ? 1 : 0; kind[r * n + c] = k;
    }
    [[0, 0], [0, n - 7], [n - 7, 0]].forEach(function (p) {
      for (var dr = -1; dr <= 7; dr++) for (var dc = -1; dc <= 7; dc++) {
        var inside = dr >= 0 && dr <= 6 && dc >= 0 && dc <= 6;
        var dark = inside && (dr === 0 || dr === 6 || dc === 0 || dc === 6 || (dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4));
        set(p[0] + dr, p[1] + dc, dark, K_FINDER);
      }
    });
    for (i = 8; i < n - 8; i++) { set(6, i, i % 2 === 0, K_TIMING); set(i, 6, i % 2 === 0, K_TIMING); }
    var al = VERS[v].al, last = al.length - 1;
    al.forEach(function (a, ia) {
      al.forEach(function (b, ib) {
        if ((ia === 0 && ib === 0) || (ia === 0 && ib === last) || (ia === last && ib === 0)) return;
        for (var dr = -2; dr <= 2; dr++) for (var dc = -2; dc <= 2; dc++)
          set(a + dr, b + dc, Math.max(Math.abs(dr), Math.abs(dc)) !== 1, K_ALIGN);
      });
    });
    var data = (1 << 3) | mask, rem = data;
    for (i = 0; i < 10; i++) rem = (rem << 1) ^ ((rem >>> 9) * 0x537);
    var bits = ((data << 10) | rem) ^ 0x5412;
    function fb(j) { return (bits >>> j) & 1; }
    for (i = 0; i <= 5; i++) set(i, 8, fb(i), K_FORMAT);
    set(7, 8, fb(6), K_FORMAT); set(8, 8, fb(7), K_FORMAT); set(8, 7, fb(8), K_FORMAT);
    for (i = 9; i < 15; i++) set(8, 14 - i, fb(i), K_FORMAT);
    for (i = 0; i < 8; i++) set(8, n - 1 - i, fb(i), K_FORMAT);
    for (i = 8; i < 15; i++) set(n - 15 + i, 8, fb(i), K_FORMAT);
    set(n - 8, 8, 1, K_FORMAT);
    if (v >= 7) {
      rem = v;
      for (i = 0; i < 12; i++) rem = (rem << 1) ^ ((rem >>> 11) * 0x1F25);
      var vb = (v << 12) | rem;
      for (i = 0; i < 18; i++) {
        var a = n - 11 + i % 3, b = Math.floor(i / 3), bit = (vb >>> i) & 1;
        set(b, a, bit, K_FORMAT); set(a, b, bit, K_FORMAT);
      }
    }
    var pos = [];
    for (var right = n - 1; right >= 1; right -= 2) {
      if (right === 6) right = 5;
      for (var vert = 0; vert < n; vert++) for (var j = 0; j < 2; j++) {
        var x = right - j, upward = ((right + 1) & 2) === 0, y = upward ? n - 1 - vert : vert;
        if (fn[y * n + x] < 0) pos.push(y * n + x);
      }
    }
    return { n: n, fn: fn, kind: kind, pos: pos };
  }

  function utf8(s) {
    var out = [], i, c;
    for (i = 0; i < s.length; i++) {
      c = s.codePointAt(i); if (c > 0xffff) i++;
      if (c < 0x80) out.push(c);
      else if (c < 0x800) out.push(0xc0 | (c >> 6), 0x80 | (c & 63));
      else if (c < 0x10000) out.push(0xe0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63));
      else out.push(0xf0 | (c >> 18), 0x80 | ((c >> 12) & 63), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63));
    }
    return out;
  }

  /* ---------- Encoder with steerable free bits ---------- */
  function Encoder(text, v, mask) {
    var V = VERS[v], B = V.b, k = V.k, e = V.e, M = buildMatrix(v, mask), n = M.n;
    var bytes = utf8(text), mb = [], i, b, p;
    function push(val, len) { for (var q = len - 1; q >= 0; q--) mb.push((val >>> q) & 1); }
    push(4, 4); push(bytes.length, 8); bytes.forEach(function (x) { push(x, 8); });
    var cap = B * k * 8;
    if (mb.length > cap) throw new Error('too long');
    for (i = 0; i < 4 && mb.length < cap; i++) mb.push(0);
    var gen = rsGen(e), nb = (k + e) * 8, W = Math.ceil(nb / 32);
    this.n = n; this.v = v; this.mask = mask; this.kind = M.kind; this.blocks = []; this.ecc = e; this.pre = new Uint8Array(n * n);
    for (b = 0; b < B; b++) {
      var data = new Uint8Array(k), free = [];
      for (p = 0; p < k * 8; p++) {
        if (b * k * 8 + p < mb.length) { if (mb[b * k * 8 + p]) data[p >> 3] |= 0x80 >> (p & 7); }
        else free.push(p);
      }
      var c0 = new Uint32Array(W), ecc = rsEnc(data, e, gen);
      var put = function (arr, off, by, base) {
        for (var z = 0; z < by.length; z++) for (var t = 0; t < 8; t++)
          if (by[z] & (0x80 >> t)) { var q = base + z * 8 + t; arr[off + (q >>> 5)] |= 1 << (q & 31); }
      };
      put(c0, 0, data, 0); put(c0, 0, ecc, k * 8);
      var rows = new Uint32Array(free.length * W), tmp = new Uint8Array(k);
      for (i = 0; i < free.length; i++) {
        p = free[i]; tmp[p >> 3] = 0x80 >> (p & 7);
        rows[i * W + (p >>> 5)] |= 1 << (p & 31);
        put(rows, i * W, rsEnc(tmp, e, gen), k * 8);
        tmp[p >> 3] = 0;
      }
      this.blocks.push({ W: W, c0: c0, rows: rows, nrows: free.length, state: new Uint8Array(free.length), active: free.length, pr: [], pq: [], pw: [] });
    }
    var N = n * n;
    this.cellBlock = new Int8Array(N).fill(-1); this.cellBit = new Int32Array(N);
    this.known = new Int8Array(N); this.want = new Int8Array(N).fill(-1); this.dead = new Uint8Array(N);
    this.mk = new Uint8Array(N);
    for (i = 0; i < N; i++) { this.known[i] = M.fn[i]; this.mk[i] = maskAt(mask, Math.floor(i / n), i % n) ? 1 : 0; }
    var totalBits = B * (k + e) * 8;
    for (var t = 0; t < M.pos.length; t++) {
      var cell = M.pos[t];
      if (t >= totalBits) { this.known[cell] = this.mk[cell]; this.cellBlock[cell] = -2; continue; }
      var s = t >> 3, j = t & 7, blk, idx;
      if (s < B * k) { blk = s % B; idx = Math.floor(s / B); }
      else { blk = (s - B * k) % B; idx = k + Math.floor((s - B * k) / B); }
      var bit = idx * 8 + j;
      this.cellBlock[cell] = blk; this.cellBit[cell] = bit;
      if (idx < k && blk * k * 8 + bit < mb.length) {
        var val = (this.blocks[blk].c0[bit >>> 5] >>> (bit & 31)) & 1;
        this.known[cell] = val ^ this.mk[cell];
      }
    }
  }
  Encoder.prototype.capacity = function () { var s = 0; this.blocks.forEach(function (b) { s += b.active; }); return s; };
  Encoder.prototype.control = function (cell, wantDark) {
    var w = wantDark ? 1 : 0;
    if (this.known[cell] >= 0) return this.known[cell] === w;
    if (this.want[cell] >= 0) return this.want[cell] === w;
    if (this.dead[cell]) return false;
    var B = this.blocks[this.cellBlock[cell]], q = this.cellBit[cell], W = B.W, qw = q >>> 5, qm = 1 << (q & 31), rows = B.rows, r, i, j, pv = -1;
    for (r = 0; r < B.nrows; r++) if (!B.state[r] && (rows[r * W + qw] & qm)) { pv = r; break; }
    if (pv < 0) { this.dead[cell] = 1; return false; }
    B.state[pv] = 1; B.active--;
    var po = pv * W;
    for (r = 0; r < B.nrows; r++) {
      if (r === pv) continue;
      i = r * W;
      if (rows[i + qw] & qm) for (j = 0; j < W; j++) rows[i + j] ^= rows[po + j];
    }
    B.pr.push(pv); B.pq.push(q); B.pw.push(w ^ this.mk[cell]);
    this.want[cell] = w;
    return true;
  };
  Encoder.prototype.snapshot = function () {
    return {
      b: this.blocks.map(function (B) { return { rows: B.rows.slice(), state: B.state.slice(), active: B.active, np: B.pr.length }; }),
      want: this.want.slice(), dead: this.dead.slice()
    };
  };
  Encoder.prototype.restore = function (s) {
    this.blocks.forEach(function (B, i) {
      B.rows.set(s.b[i].rows); B.state.set(s.b[i].state); B.active = s.b[i].active;
      B.pr.length = B.pq.length = B.pw.length = s.b[i].np;
    });
    this.want.set(s.want); this.dead.set(s.dead);
  };
  Encoder.prototype.solve = function () {
    var self = this, N = this.n * this.n, mod = new Uint8Array(N);
    var cw = this.blocks.map(function (B) {
      var c = B.c0.slice(), i, j, q, o;
      for (i = 0; i < B.pr.length; i++) {
        q = B.pq[i];
        if (((c[q >>> 5] >>> (q & 31)) & 1) !== B.pw[i]) { o = B.pr[i] * B.W; for (j = 0; j < B.W; j++) c[j] ^= B.rows[o + j]; }
      }
      return c;
    });
    for (var cell = 0; cell < N; cell++) {
      if (this.known[cell] >= 0) { mod[cell] = this.known[cell]; continue; }
      var q2 = this.cellBit[cell];
      mod[cell] = ((cw[this.cellBlock[cell]][q2 >>> 5] >>> (q2 & 31)) & 1) ^ self.mk[cell];
    }
    return mod;
  };

  /* ---------- Marker alphabet: strokes on a grid, x-height rows 2-5, baseline row 5 ---------- */
  var FONT = {
    a: [3, [[2, 2], [1, 2], [0, 3], [0, 4], [1, 5], [2, 4]], [[2, 2], [2, 5]]],
    b: [3, [[0, 0], [0, 5]], [[0, 3], [1, 2], [2, 3], [2, 4], [1, 5], [0, 5]]],
    c: [3, [[2, 2], [1, 2], [0, 3], [0, 4], [1, 5], [2, 5]]],
    d: [3, [[2, 0], [2, 5]], [[2, 3], [1, 2], [0, 3], [0, 4], [1, 5], [2, 5]]],
    e: [3, [[0, 4], [2, 4], [2, 3], [1, 2], [0, 3], [0, 4], [1, 5], [2, 5]]],
    f: [3, [[2, 0], [1, 1], [1, 5]], [[0, 2], [2, 2]]],
    g: [3, [[2, 2], [1, 2], [0, 3], [0, 4], [1, 5], [2, 5]], [[2, 2], [2, 6], [1, 7], [0, 7]]],
    h: [3, [[0, 0], [0, 5]], [[0, 3], [1, 2], [2, 3], [2, 5]]],
    i: [1, [[0, 2], [0, 5]], [[0, 0]]],
    j: [2, [[1, 2], [1, 6], [0, 7]], [[1, 0]]],
    k: [3, [[0, 0], [0, 5]], [[2, 2], [1, 3], [0, 4]], [[1, 4], [2, 5]]],
    l: [2, [[0, 0], [0, 4], [1, 5]]],
    m: [5, [[0, 2], [0, 5]], [[0, 3], [1, 2], [2, 3], [2, 5]], [[2, 3], [3, 2], [4, 3], [4, 5]]],
    n: [3, [[0, 2], [0, 5]], [[0, 3], [1, 2], [2, 3], [2, 5]]],
    o: [3, [[1, 2], [0, 3], [0, 4], [1, 5], [2, 4], [2, 3], [1, 2]]],
    p: [3, [[0, 2], [0, 7]], [[0, 3], [1, 2], [2, 3], [2, 4], [1, 5], [0, 5]]],
    q: [3, [[2, 2], [2, 7]], [[2, 3], [1, 2], [0, 3], [0, 4], [1, 5], [2, 5]]],
    r: [3, [[0, 2], [0, 5]], [[0, 3], [1, 2], [2, 2]]],
    s: [3, [[2, 1], [1, 1], [0, 2], [1, 3], [2, 4], [1, 5], [0, 5]]],
    t: [3, [[1, 0], [1, 4], [2, 5]], [[0, 2], [2, 2]]],
    u: [3, [[0, 2], [0, 4], [1, 5], [2, 4]], [[2, 2], [2, 5]]],
    v: [3, [[0, 2], [0, 4], [1, 5], [2, 4], [2, 2]]],
    w: [5, [[0, 2], [0, 4], [1, 5], [2, 4], [2, 3]], [[2, 4], [3, 5], [4, 4], [4, 2]]],
    x: [3, [[0, 2], [1, 3], [1, 4], [2, 5]], [[2, 2], [1, 3]], [[1, 4], [0, 5]]],
    y: [3, [[0, 2], [0, 4], [1, 5], [2, 4]], [[2, 2], [2, 6], [1, 7], [0, 7]]],
    z: [3, [[0, 2], [2, 2], [0, 4], [0, 5], [2, 5]]],
    A: [3, [[0, 5], [0, 1], [1, 0], [2, 1], [2, 5]], [[0, 3], [2, 3]]],
    B: [3, [[0, 0], [0, 5]], [[0, 0], [1, 0], [2, 1], [1, 2], [2, 3], [2, 4], [1, 5], [0, 5]], [[0, 2], [1, 2]]],
    C: [3, [[2, 1], [1, 0], [0, 1], [0, 4], [1, 5], [2, 4]]],
    D: [3, [[0, 0], [0, 5]], [[0, 0], [1, 0], [2, 1], [2, 4], [1, 5], [0, 5]]],
    E: [3, [[2, 0], [0, 0], [0, 5], [2, 5]], [[0, 2], [1, 2]]],
    F: [3, [[2, 0], [0, 0], [0, 5]], [[0, 2], [1, 2]]],
    G: [3, [[2, 1], [1, 0], [0, 1], [0, 4], [1, 5], [2, 4], [2, 3], [1, 3]]],
    H: [3, [[0, 0], [0, 5]], [[2, 0], [2, 5]], [[0, 3], [2, 3]]],
    I: [3, [[1, 0], [1, 5]], [[0, 0], [2, 0]], [[0, 5], [2, 5]]],
    J: [3, [[2, 0], [2, 4], [1, 5], [0, 4]]],
    K: [3, [[0, 0], [0, 5]], [[2, 0], [0, 2]], [[1, 3], [2, 4], [2, 5]]],
    L: [3, [[0, 0], [0, 5], [2, 5]]],
    M: [5, [[0, 5], [0, 0], [2, 2], [4, 0], [4, 5]]],
    N: [4, [[0, 5], [0, 0], [3, 3]], [[3, 0], [3, 5]]],
    O: [3, [[1, 0], [0, 1], [0, 4], [1, 5], [2, 4], [2, 1], [1, 0]]],
    P: [3, [[0, 5], [0, 0], [1, 0], [2, 1], [2, 2], [1, 3], [0, 3]]],
    Q: [3, [[1, 0], [0, 1], [0, 4], [1, 5], [2, 4], [2, 1], [1, 0]], [[1, 3], [2, 4], [3, 5]]],
    R: [3, [[0, 5], [0, 0], [1, 0], [2, 1], [2, 2], [1, 3], [0, 3]], [[1, 3], [2, 4], [2, 5]]],
    S: [3, [[2, 0], [1, 0], [0, 1], [1, 2], [2, 3], [2, 4], [1, 5], [0, 5]]],
    T: [3, [[0, 0], [2, 0]], [[1, 0], [1, 5]]],
    U: [3, [[0, 0], [0, 4], [1, 5], [2, 4], [2, 0]]],
    V: [3, [[0, 0], [0, 3], [1, 4], [1, 5]], [[2, 0], [2, 3], [1, 4]]],
    W: [5, [[0, 0], [0, 4], [1, 5], [2, 4], [2, 2]], [[2, 4], [3, 5], [4, 4], [4, 0]]],
    X: [3, [[0, 0], [0, 1], [1, 2], [1, 3], [2, 4], [2, 5]], [[2, 0], [2, 1], [1, 2]], [[1, 3], [0, 4], [0, 5]]],
    Y: [3, [[0, 0], [0, 1], [1, 2], [1, 5]], [[2, 0], [2, 1], [1, 2]]],
    Z: [3, [[0, 0], [2, 0], [2, 1], [0, 3], [0, 5], [2, 5]]],
    '0': [3, [[1, 0], [0, 1], [0, 4], [1, 5], [2, 4], [2, 1], [1, 0]]],
    '1': [3, [[0, 1], [1, 0], [1, 5]], [[0, 5], [2, 5]]],
    '2': [3, [[0, 1], [1, 0], [2, 1], [2, 2], [0, 4], [0, 5], [2, 5]]],
    '3': [3, [[0, 0], [1, 0], [2, 1], [1, 2], [2, 3], [2, 4], [1, 5], [0, 5]]],
    '4': [3, [[0, 0], [0, 3], [2, 3]], [[2, 0], [2, 5]]],
    '5': [3, [[2, 0], [0, 0], [0, 2], [1, 2], [2, 3], [2, 4], [1, 5], [0, 5]]],
    '6': [3, [[2, 0], [1, 0], [0, 1], [0, 4], [1, 5], [2, 4], [2, 3], [1, 2], [0, 3]]],
    '7': [3, [[0, 0], [2, 0], [2, 1], [1, 2], [1, 5]]],
    '8': [3, [[1, 0], [0, 1], [1, 2], [2, 1], [1, 0]], [[1, 2], [0, 3], [0, 4], [1, 5], [2, 4], [2, 3], [1, 2]]],
    '9': [3, [[2, 2], [1, 3], [0, 2], [0, 1], [1, 0], [2, 1], [2, 4], [1, 5], [0, 5]]],
    '!': [1, [[0, 0], [0, 3]], [[0, 5]]],
    '?': [3, [[0, 1], [1, 0], [2, 1], [2, 2], [1, 3]], [[1, 5]]],
    '.': [1, [[0, 5]]],
    ',': [2, [[1, 5], [0, 6]]],
    "'": [1, [[0, 0], [0, 1]]],
    '-': [3, [[0, 3], [2, 3]]],
    '+': [3, [[1, 2], [1, 4]], [[0, 3], [2, 3]]],
    ':': [1, [[0, 2]], [[0, 5]]],
    '/': [3, [[2, 0], [2, 1], [1, 2], [1, 3], [0, 4], [0, 5]]],
    '\u2665': [5, [[2, 2], [1, 1], [0, 2], [0, 3], [2, 5], [4, 3], [4, 2], [3, 1], [2, 2]]]
  };
  var ALIAS = { '\u2764': '\u2665', '\u2661': '\u2665', '\uff01': '!', '\uff1f': '?', '\u2019': "'", '\uff0c': ',', '\u3002': '.', '*': '\u2665' };

  /* ---------- Doodles: same grid strokes ---------- */
  var DOODLES = [
    { id: 'heart', name: '愛心', s: [[[3, 1], [2, 0], [1, 0], [0, 1], [0, 2], [3, 5], [6, 2], [6, 1], [5, 0], [4, 0], [3, 1]]] },
    { id: 'cat', name: '貓咪', s: [[[2, 2], [0, 0], [0, 5], [1, 6], [5, 6], [6, 5], [6, 0], [4, 2], [2, 2]], [[2, 4]], [[4, 4]]] },
    { id: 'smile', name: '笑臉', s: [[[2, 0], [4, 0], [6, 2], [6, 4], [4, 6], [2, 6], [0, 4], [0, 2], [2, 0]], [[2, 2]], [[4, 2]], [[2, 4], [4, 4]]] },
    { id: 'mushroom', name: '蘑菇', f: [1], s: [[[0, 3], [0, 2], [2, 0], [4, 0], [6, 2], [6, 3], [0, 3]], [[2, 4], [2, 6], [4, 6], [4, 4]]] },
    { id: 'crown', name: '皇冠', s: [[[0, 0], [2, 2], [4, 0], [6, 2], [8, 0], [8, 4], [0, 4], [0, 0]]] },
    { id: 'fish', name: '小魚', s: [[[0, 2], [2, 0], [4, 0], [6, 2], [4, 4], [2, 4], [0, 2]], [[6, 2], [8, 0], [8, 4], [6, 2]], [[3, 2]]] },
    { id: 'tulip', name: '鬱金香', s: [[[0, 0], [0, 2], [1, 3], [3, 3], [4, 2], [4, 0], [3, 1], [2, 0], [1, 1], [0, 0]], [[2, 4], [2, 7]], [[1, 6], [0, 5]]] },
    { id: 'sun', name: '太陽', s: [[[3, 2], [2, 3], [3, 4], [4, 3], [3, 2]], [[3, 0]], [[0, 3]], [[6, 3]], [[3, 6]], [[1, 1]], [[5, 1]], [[1, 5]], [[5, 5]]] },
    { id: 'cherry', name: '櫻桃', s: [[[2, 0], [1, 1], [1, 3]], [[2, 0], [5, 3]], [[1, 4], [0, 5], [1, 6], [2, 5], [1, 4]], [[5, 4], [4, 5], [5, 6], [6, 5], [5, 4]]] },
    { id: 'boat', name: '小船', f: [2], s: [[[0, 4], [1, 5], [5, 5], [6, 4]], [[3, 0], [3, 4]], [[3, 0], [5, 2], [4, 2]]] },
    { id: 'house', name: '房子', f: [0, 1], s: [[[0, 3], [3, 0], [6, 3]], [[1, 3], [1, 6], [5, 6], [5, 3]]] },
    { id: 'moon', name: '月亮', s: [[[3, 0], [1, 0], [0, 1], [0, 5], [1, 6], [3, 6], [2, 5], [2, 1], [3, 0]]] },
    { id: 'arrow', name: '箭頭', s: [[[0, 2], [5, 2]], [[3, 0], [5, 2], [3, 4]]] },
    { id: 'mug', name: '杯子', s: [[[0, 0], [0, 4], [1, 5], [3, 5], [4, 4], [4, 0], [0, 0]], [[5, 1], [6, 2], [6, 3], [5, 4]]] },
    { id: 'gem', name: '寶石', s: [[[2, 0], [0, 2], [2, 4], [4, 2], [2, 0]]] },
    { id: 'heart2', name: '小愛心', s: [[[2, 1], [1, 0], [0, 1], [0, 2], [2, 4], [4, 2], [4, 1], [3, 0], [2, 1]]] },
    { id: 'spark', name: '亮晶晶', s: [[[2, 0], [2, 4]], [[0, 2], [4, 2]]] },
    { id: 'flower', name: '小花', s: [[[2, 0], [1, 1], [0, 2], [1, 3], [2, 4], [3, 3], [4, 2], [3, 1], [2, 0]], [[2, 2]], [[2, 5], [2, 8]], [[3, 6], [4, 5]]] },
    { id: 'bottle', name: '香水瓶', pack: 'brand',
      big: [[[3, 0], [5, 0], [5, 2], [3, 2], [3, 0]], [[4, 3]], [[2, 4], [6, 4], [8, 6], [8, 11], [7, 12], [1, 12], [0, 11], [0, 6], [2, 4]], [[3, 8], [5, 8]]],
      s: [[[1, 0], [3, 0]], [[2, 1], [2, 2]], [[1, 3], [0, 4], [0, 7], [1, 8], [3, 8], [4, 7], [4, 4], [3, 3], [1, 3]], [[2, 6]]] },
    { id: 'candle', name: '蠟燭', pack: 'brand',
      big: [[[4, 0], [2, 2], [2, 3], [3, 4], [5, 4], [6, 3], [6, 2], [4, 0]], [[4, 5]], [[0, 6], [8, 6], [8, 12], [0, 12], [0, 6]], [[3, 9], [5, 9]]],
      s: [[[2, 0], [1, 1], [2, 2], [3, 1], [2, 0]], [[2, 3]], [[0, 4], [4, 4], [4, 8], [0, 8], [0, 4]]] },
    { id: 'drop', name: '精油滴', pack: 'brand',
      big: [[[4, 1], [1, 4], [0, 5], [0, 8], [3, 11], [5, 11], [8, 8], [8, 5], [5, 2], [4, 1]], [[4, 0]], [[2, 6], [2, 7]]],
      s: [[[2, 0], [0, 2], [0, 4], [1, 5], [3, 5], [4, 4], [4, 2], [2, 0]]] },
    { id: 'sprig', name: '枝葉', pack: 'brand', s: [[[2, 8], [2, 1]], [[1, 5], [0, 4]], [[3, 4], [4, 3]], [[1, 2], [0, 1]], [[3, 1], [4, 0]]] },
    { id: 'bowl', name: '玻璃碗', pack: 'brand', f: [1], s: [[[0, 0], [6, 0]], [[0, 0], [0, 1], [2, 3], [4, 3], [6, 1], [6, 0]], [[2, 4], [4, 4]]] },
    { id: 'donut', name: '甜甜圈', pack: 'brand', s: [[[2, 0], [4, 0], [6, 2], [6, 4], [4, 6], [2, 6], [0, 4], [0, 2], [2, 0]], [[3, 2], [2, 3], [3, 4], [4, 3], [3, 2]]] }
  ];

  /* at double size, cut right-angle corners by one cell so bowls come out round */
  function roundPts(pts) {
    var m = pts.length, closed = m > 3 && pts[0][0] === pts[m - 1][0] && pts[0][1] === pts[m - 1][1], out = [], i;
    function sg(a) { return a > 0 ? 1 : a < 0 ? -1 : 0; }
    function cut(a, v, b) {
      var d1 = [sg(v[0] - a[0]), sg(v[1] - a[1])], d2 = [sg(b[0] - v[0]), sg(b[1] - v[1])];
      var l1 = Math.max(Math.abs(v[0] - a[0]), Math.abs(v[1] - a[1])), l2 = Math.max(Math.abs(b[0] - v[0]), Math.abs(b[1] - v[1]));
      if (d1[0] * d2[0] + d1[1] * d2[1] !== 0 || l1 < 2 || l2 < 2) return [v];
      return [[v[0] - d1[0], v[1] - d1[1]], [v[0] + d2[0], v[1] + d2[1]]];
    }
    for (i = 0; i < m; i++) {
      if (i > 0 && i < m - 1) out = out.concat(cut(pts[i - 1], pts[i], pts[i + 1]));
      else if (closed && i === 0) { var c = cut(pts[m - 2], pts[0], pts[1]); out.push(c[c.length - 1]); if (c.length > 1) out.closeWith = c[0]; }
      else if (closed && i === m - 1) { if (out.closeWith) out.push(out.closeWith); out.push(out[0]); }
      else out.push(pts[i]);
    }
    return out;
  }
  function trace(pts, s, ox, oy) {
    var out = [], i, j;
    if (s > 1) {
      pts = pts.map(function (p) { return [p[0] * s, p[1] * s]; });
      pts = pts.length === 1 ? [pts[0], [pts[0][0], pts[0][1] + 1]] : roundPts(pts);
      s = 1;
    }
    for (i = 0; i < pts.length; i++) {
      var x = pts[i][0] * s + ox, y = pts[i][1] * s + oy;
      if (!i) { out.push([x, y]); continue; }
      var px = out[out.length - 1][0], py = out[out.length - 1][1], dx = x - px, dy = y - py, st = Math.max(Math.abs(dx), Math.abs(dy));
      for (j = 1; j <= st; j++) out.push([px + Math.round(dx * j / st), py + Math.round(dy * j / st)]);
    }
    return out;
  }
  /* shape: {strokes:[[ [x,y],.. ]], cells:[[x,y]], halo:[[x,y]], w, h} with origin at 0,0 */
  function makeShape(strokes, withInterior) {
    var key = function (x, y) { return x + ',' + y; }, set = {}, cells = [], halo = [], hs = {}, minX = 1e9, minY = 1e9, maxX = -1e9, maxY = -1e9;
    strokes.forEach(function (st) { st.forEach(function (p) {
      if (!set[key(p[0], p[1])]) { set[key(p[0], p[1])] = 1; cells.push(p); }
      minX = Math.min(minX, p[0]); maxX = Math.max(maxX, p[0]); minY = Math.min(minY, p[1]); maxY = Math.max(maxY, p[1]);
    }); });
    function addHalo(x, y) { var k = key(x, y); if (!set[k] && !hs[k]) { hs[k] = 1; halo.push([x, y]); } }
    cells.forEach(function (p) { for (var dy = -1; dy <= 1; dy++) for (var dx = -1; dx <= 1; dx++) if (dx || dy) addHalo(p[0] + dx, p[1] + dy); });
    if (withInterior) {
      var seen = {}, q = [[minX - 1, minY - 1]], head = 0; seen[key(minX - 1, minY - 1)] = 1;
      while (head < q.length) {
        var c = q[head++];
        [[1, 0], [-1, 0], [0, 1], [0, -1]].forEach(function (d) {
          var x = c[0] + d[0], y = c[1] + d[1], k = key(x, y);
          if (x < minX - 1 || x > maxX + 1 || y < minY - 1 || y > maxY + 1 || seen[k] || set[k]) return;
          seen[k] = 1; q.push([x, y]);
        });
      }
      for (var y = minY; y <= maxY; y++) for (var x = minX; x <= maxX; x++) if (!seen[key(x, y)]) addHalo(x, y);
    }
    return { strokes: strokes, cells: cells, halo: halo, minX: minX, minY: minY, maxX: maxX, maxY: maxY };
  }
  DOODLES.forEach(function (d) {
    d.shape = makeShape(d.s.map(function (st) { return trace(st, 1, 0, 0); }), true);
    d.shape2 = makeShape(d.big ? d.big.map(function (st) { return trace(st, 1, 0, 0); }) : d.s.map(function (st) { return trace(st, 2, 0, 0); }), false); /* double size, inside left free */
  });

  function glyphOf(ch) { if (ALIAS[ch]) ch = ALIAS[ch]; return FONT[ch] ? ch : null; }
  function cleanMessage(msg) {
    var out = '', dropped = '';
    Array.from(msg || '').forEach(function (ch) {
      if (/\s/.test(ch)) out += ' ';
      else if (glyphOf(ch)) out += glyphOf(ch);
      else if (dropped.indexOf(ch) < 0) dropped += ch;
    });
    return { text: out.replace(/\s+/g, ' ').trim(), dropped: dropped };
  }
  function wordWidth(w, s) { var x = 0; Array.from(w).forEach(function (ch) { x += (FONT[ch][0] + 1) * s; }); return x - s; }
  function lineShape(str, s) {
    var strokes = [], x = 0;
    Array.from(str).forEach(function (ch) {
      if (ch === ' ') { x += 2 * s; return; }
      var g = FONT[ch];
      for (var i = 1; i < g.length; i++) strokes.push(trace(g[i], s, x, 0));
      x += (g[0] + 1) * s;
    });
    var sh = makeShape(strokes, false); sh.text = str; return sh;
  }
  function wrapWords(words, s, maxW) {
    var lines = [], cur = '', pieces = [], splits = 0;
    words.forEach(function (w) {
      if (wordWidth(w, s) <= maxW) { pieces.push(w); return; }
      var part = ''; splits++;
      Array.from(w).forEach(function (ch) {
        if (part && wordWidth(part + ch, s) > maxW) { pieces.push(part); part = ch; } else part += ch;
      });
      if (part) pieces.push(part);
    });
    pieces.forEach(function (w) {
      var t = cur ? cur + ' ' + w : w;
      if (cur && wordWidth(t.replace(/ /g, 'i'), s) + (t.split(' ').length - 1) * s > maxW) { lines.push(cur); cur = w; } else cur = t;
    });
    if (cur) lines.push(cur);
    lines.splits = splits;
    return lines;
  }

  function rng32(seed) {
    var a = seed >>> 0;
    return function () { a = (a + 0x6D2B79F5) >>> 0; var t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  }

  /* cost of putting a shape at (ox,oy); Infinity when a stroke would hit a module that must stay light */
  function evalShape(enc, sh, ox, oy, blocked) {
    var n = enc.n, i, x, y, c, k, cost = 0;
    for (i = 0; i < sh.cells.length; i++) {
      x = sh.cells[i][0] + ox; y = sh.cells[i][1] + oy;
      if (x < 0 || y < 0 || x >= n || y >= n) return Infinity;
      c = y * n + x; k = enc.kind[c];
      if (blocked[c] || k === K_FINDER || k === K_ALIGN || enc.known[c] === 0 || enc.dead[c] || enc.want[c] === 0) return Infinity;
    }
    for (i = 0; i < sh.halo.length; i++) {
      x = sh.halo[i][0] + ox; y = sh.halo[i][1] + oy;
      if (x < 0 || y < 0 || x >= n || y >= n) continue;
      c = y * n + x;
      if (enc.known[c] === 1 || enc.want[c] === 1) cost += enc.kind[c] === K_FINDER || enc.kind[c] === K_ALIGN ? 1 : 3;
    }
    return cost;
  }
  function markBlocked(enc, sh, ox, oy, blocked, rad) {
    var n = enc.n;
    sh.cells.forEach(function (p) {
      for (var dy = -rad; dy <= rad; dy++) for (var dx = -rad; dx <= rad; dx++) {
        var x = p[0] + ox + dx, y = p[1] + oy + dy;
        if (x >= 0 && y >= 0 && x < n && y < n) blocked[y * n + x] = 1;
      }
    });
  }

  function placeText(enc, text) {
    var n = enc.n, words = text.split(' '), best = null, scales = [2, 1], si, wi;
    var cleanR = n - 1;
    for (; cleanR > 10; cleanR--) { var cnt = 0; for (var r = 9; r < n - 9; r++) if (enc.known[r * n + cleanR] < 0) cnt++; if (cnt >= (n - 18) * 0.7) break; }
    for (si = 0; si < scales.length && !best; si++) {
      var s = scales[si], seen = {}, widths = [n, cleanR + 1, cleanR - 6, cleanR - 10, cleanR - 14, cleanR - 18];
      for (wi = 0; wi < widths.length; wi++) {
        if (widths[wi] < 5 * s) continue;
        var lines = wrapWords(words, s, widths[wi]), sig = lines.join('|');
        if (seen[sig] || lines.length > 5 || (s > 1 && lines.splits)) continue;
        seen[sig] = 1;
        var shapes = lines.map(function (l) { return lineShape(l, s); });
        for (var y0 = 0; y0 < n - 4; y0++) {
          var blocked = enc.pre.slice(), cost = 0, placed = [], cur = y0, ok = true;
          for (var li = 0; li < shapes.length && ok; li++) {
            var sh = shapes[li], found = null, yEnd = li ? cur + 12 : cur;
            for (var y = cur; y <= yEnd && !found; y++) {
              if (y + sh.maxY >= n) break;
              var ctr = Math.max(0, Math.round((Math.min(cleanR + 1, n) - (sh.maxX + 1)) / 2));
              for (var x = -sh.minX; x + sh.maxX < n; x++) {
                var c = evalShape(enc, sh, x, y, blocked);
                if (c === Infinity) continue;
                c += 0.4 * Math.abs(x - ctr);
                if (!found || c < found.c) found = { x: x, y: y, c: c };
              }
            }
            if (!found) { ok = false; break; }
            markBlocked(enc, sh, found.x, found.y, blocked, 1);
            placed.push({ shape: sh, x: found.x, y: found.y });
            cost += found.c + (li ? 0.7 * (found.y - cur) : 0); cur = found.y + 6 * s;
          }
          if (!ok) continue;
          var top = placed[0].y + shapes[0].minY, bot = placed[placed.length - 1].y + shapes[shapes.length - 1].maxY;
          cost += 0.6 * Math.abs((top + bot) / 2 - n / 2) + lines.length * 2 + lines.splits * 40;
          if (!best || cost < best.cost) best = { cost: cost, placed: placed, scale: s, splits: lines.splits };
        }
      }
    }
    return best;
  }

  /* keep a square for a picture: the modules under it are steered to match the picture's own light and dark,
     so the scanner reads the picture as correct data instead of damage */
  function reserveImage(enc, image) {
    var n = enc.n, m = image.size, c0 = Math.round((n - m) / 2), best = null, dx, dy, x, y;
    for (dy = -6; dy <= 6; dy++) for (dx = -6; dx <= 6; dx++) {
      var x0 = c0 + dx, y0 = c0 + dy, score = Math.abs(dx) + Math.abs(dy);
      if (x0 < 0 || y0 < 0 || x0 + m > n || y0 + m > n) continue;
      for (y = 0; y < m; y++) for (x = 0; x < m; x++) {
        var c = (y0 + y) * n + x0 + x, k = enc.kind[c];
        if (k === K_FINDER || k === K_ALIGN) score += 100;
        else if (enc.known[c] >= 0 && enc.known[c] !== image.dark[y * m + x]) score += 10;
      }
      if (!best || score < best.score) best = { x: x0, y: y0, score: score };
    }
    for (y = 0; y < m; y++) for (x = 0; x < m; x++) enc.control((best.y + y) * n + best.x + x, !!image.dark[y * m + x]);
    for (y = -1; y <= m; y++) for (x = -1; x <= m; x++) {
      var px = best.x + x, py = best.y + y;
      if (px >= 0 && py >= 0 && px < n && py < n) enc.pre[py * n + px] = 1;
    }
    return { x: best.x, y: best.y, m: m };
  }

  /* ---------- Compose: text, doodles, tidy-up ---------- */
  function compose(url, message, seed, allow, big, image) {
    var rnd = rng32(seed * 2654435761 + 97), mask = Math.floor(rnd() * 8), cm = cleanMessage(message), bytes = utf8(url).length;
    var enc = null, text = null, warn = [], items = [], vs = [5, 6, 7, 8, 9], i, first = null, fall = null;
    for (i = 0; i < vs.length; i++) {
      if (bytes + 2 > VERS[vs[i]].k * VERS[vs[i]].b) continue;
      var e2 = new Encoder(url, vs[i], mask);
      if (image) e2.img = reserveImage(e2, image);
      if (!first) first = e2;
      if (!cm.text) { enc = e2; break; }
      var t = placeText(e2, cm.text);
      if (t && !t.splits) { enc = e2; text = t; break; }
      if (t && (!fall || t.splits < fall.t.splits)) fall = { e: e2, t: t };
    }
    if (!first) throw new Error('too long');
    if (!enc && fall) { enc = fall.e; text = fall.t; warn.push('split'); }
    if (!enc) { enc = first; warn.push('nofit'); }
    if (cm.dropped) warn.push('dropped:' + cm.dropped);
    var n = enc.n, blocked = enc.pre.slice(), gaps = 0;
    if (text) {
      text.placed.forEach(function (p) {
        p.shape.cells.forEach(function (c) { if (!enc.control((c[1] + p.y) * n + c[0] + p.x, true)) gaps++; });
        markBlocked(enc, p.shape, p.x, p.y, blocked, 2);
        items.push({ kind: 'text', shape: p.shape, x: p.x, y: p.y });
      });
      text.placed.forEach(function (p) {
        p.shape.halo.forEach(function (c) { var x = c[0] + p.x, y = c[1] + p.y; if (x >= 0 && y >= 0 && x < n && y < n) enc.control(y * n + x, false); });
      });
    }
    /* doodles */
    var order = DOODLES.filter(function (d) { return !allow || allow.indexOf(d.id) >= 0; }), j;
    for (i = order.length - 1; i > 0; i--) { j = Math.floor(rnd() * (i + 1)); var tmp = order[i]; order[i] = order[j]; order[j] = tmp; }
    order = order.map(function (d) { return { d: d, sh: d.shape, lim: 3, f: d.f || [] }; });
    order = order.concat(order.filter(function (o) { return o.sh.cells.length <= 16; }));
    if (big) order = order.slice(0, DOODLES.length).map(function (o) { return { d: o.d, sh: o.d.shape2, lim: 6, f: o.d.big ? [] : o.d.f || [] }; }).concat(order);
    var count = 0;
    for (i = 0; i < order.length && count < (big ? 14 : 9); i++) {
      var sh = order[i].sh, lim = order[i].lim;
      if (enc.capacity() < sh.cells.length + sh.halo.length * 0.6 + 12) continue;
      var cands = [];
      for (var y = 0; y + sh.maxY < n; y++) for (var x = 0; x + sh.maxX < n; x++) {
        var c = evalShape(enc, sh, x, y, blocked);
        if (c <= lim) cands.push({ x: x, y: y, c: c + rnd() * 2.5 });
      }
      cands.sort(function (a, b) { return a.c - b.c; });
      for (j = 0; j < Math.min(3, cands.length); j++) {
        var snap = enc.snapshot(), okAll = true, cd = cands[j];
        for (var q = 0; q < sh.cells.length && okAll; q++) okAll = enc.control((sh.cells[q][1] + cd.y) * n + sh.cells[q][0] + cd.x, true);
        if (!okAll) { enc.restore(snap); continue; }
        var miss = 0;
        sh.halo.forEach(function (h) { var hx = h[0] + cd.x, hy = h[1] + cd.y; if (hx >= 0 && hy >= 0 && hx < n && hy < n && !enc.control(hy * n + hx, false)) miss++; });
        if (miss > lim) { enc.restore(snap); continue; }
        markBlocked(enc, sh, cd.x, cd.y, blocked, 2);
        items.push({ kind: 'doodle', shape: sh, x: cd.x, y: cd.y, id: order[i].d.id, f: order[i].f });
        count++; break;
      }
    }
    /* tidy: spend what is left on quiet space with a few accents, nearest the drawings first */
    var N = n * n, dist = new Int16Array(N).fill(999), queue = [], head = 0, cell;
    items.forEach(function (it) { it.shape.cells.forEach(function (c) { var id = (c[1] + it.y) * n + c[0] + it.x; if (dist[id]) { dist[id] = 0; queue.push(id); } }); });
    if (!queue.length) { dist[Math.floor(N / 2)] = 0; queue.push(Math.floor(N / 2)); }
    while (head < queue.length) {
      cell = queue[head++]; var cy = Math.floor(cell / n), cx = cell % n;
      for (var dy = -1; dy <= 1; dy++) for (var dx = -1; dx <= 1; dx++) {
        var nx = cx + dx, ny = cy + dy;
        if (nx < 0 || ny < 0 || nx >= n || ny >= n) continue;
        if (dist[ny * n + nx] > dist[cell] + 1) { dist[ny * n + nx] = dist[cell] + 1; queue.push(ny * n + nx); }
      }
    }
    var accent = new Uint8Array(N);
    for (i = 0; i < queue.length && enc.capacity() > 0; i++) {
      cell = queue[i];
      if (enc.known[cell] >= 0 || enc.want[cell] >= 0) continue;
      var wantDark = false;
      if (dist[cell] >= 2 && rnd() < 0.13) {
        wantDark = true; cy = Math.floor(cell / n); cx = cell % n;
        for (dy = -1; dy <= 1 && wantDark; dy++) for (dx = -1; dx <= 1; dx++) {
          nx = cx + dx; ny = cy + dy;
          if (nx < 0 || ny < 0 || nx >= n || ny >= n) continue;
          var o = ny * n + nx;
          if (accent[o] || enc.known[o] === 1 || enc.want[o] === 1) { wantDark = false; break; }
        }
      }
      if (enc.control(cell, wantDark) && wantDark) accent[cell] = 1;
    }
    var mod = enc.solve(), risk = 0;
    if (enc.img) {
      /* how much of the error-correction budget the picture uses up where it could not be matched */
      var hit = {}, per = [0, 0, 0, 0];
      for (var iy = 0; iy < enc.img.m; iy++) for (var ix = 0; ix < enc.img.m; ix++) {
        var ic = (enc.img.y + iy) * n + enc.img.x + ix;
        if (mod[ic] === image.dark[iy * enc.img.m + ix] || enc.cellBlock[ic] < 0) continue;
        var key = enc.cellBlock[ic] + ':' + (enc.cellBit[ic] >> 3);
        if (!hit[key]) { hit[key] = 1; per[enc.cellBlock[ic]]++; }
      }
      risk = Math.max.apply(null, per) / Math.floor(enc.ecc / 2);
    }
    return { enc: enc, mod: mod, items: items, warn: warn, gaps: gaps, mask: mask, text: cm.text, placedText: !!text, img: enc.img || null, risk: risk };
  }

  /* ---------- Drawing ---------- */
  function f2(x) { return (Math.round(x * 100) / 100).toString(); }
  function smooth(pts, closed) {
    var m = pts.length, d = 'M' + f2(pts[0][0]) + ' ' + f2(pts[0][1]), i;
    function P(i) { if (closed) return pts[((i % (m - 1)) + (m - 1)) % (m - 1)]; return pts[Math.max(0, Math.min(m - 1, i))]; }
    for (i = 0; i < m - 1; i++) {
      var p0 = P(i - 1), p1 = P(i), p2 = P(i + 1), p3 = P(i + 2);
      d += 'C' + f2(p1[0] + (p2[0] - p0[0]) / 6) + ' ' + f2(p1[1] + (p2[1] - p0[1]) / 6) + ' ' +
        f2(p2[0] - (p3[0] - p1[0]) / 6) + ' ' + f2(p2[1] - (p3[1] - p1[1]) / 6) + ' ' + f2(p2[0]) + ' ' + f2(p2[1]);
    }
    return d;
  }
  function circle(cx, cy, r) { return 'M' + f2(cx - r) + ' ' + f2(cy) + 'a' + f2(r) + ' ' + f2(r) + ' 0 1 0 ' + f2(2 * r) + ' 0a' + f2(r) + ' ' + f2(r) + ' 0 1 0 ' + f2(-2 * r) + ' 0Z'; }
  function rrect(x, y, w, h, r) {
    return 'M' + f2(x + r) + ' ' + f2(y) + 'h' + f2(w - 2 * r) + 'q' + f2(r) + ' 0 ' + f2(r) + ' ' + f2(r) + 'v' + f2(h - 2 * r) + 'q0 ' + f2(r) + ' ' + f2(-r) + ' ' + f2(r) +
      'h' + f2(-(w - 2 * r)) + 'q' + f2(-r) + ' 0 ' + f2(-r) + ' ' + f2(-r) + 'v' + f2(-(h - 2 * r)) + 'q0 ' + f2(-r) + ' ' + f2(r) + ' ' + f2(-r) + 'Z';
  }
  function heart(cx, cy, s) {
    return 'M' + f2(cx) + ' ' + f2(cy + 0.4 * s) + 'C' + f2(cx - 0.68 * s) + ' ' + f2(cy - 0.06 * s) + ' ' + f2(cx - 0.34 * s) + ' ' + f2(cy - 0.6 * s) + ' ' + f2(cx) + ' ' + f2(cy - 0.24 * s) +
      'C' + f2(cx + 0.34 * s) + ' ' + f2(cy - 0.6 * s) + ' ' + f2(cx + 0.68 * s) + ' ' + f2(cy - 0.06 * s) + ' ' + f2(cx) + ' ' + f2(cy + 0.4 * s) + 'Z';
  }
  function star(cx, cy, R, rot) {
    var d = '', i, a, r;
    for (i = 0; i < 10; i++) { a = rot + i * Math.PI / 5 - Math.PI / 2; r = i % 2 ? R * 0.5 : R; d += (i ? 'L' : 'M') + f2(cx + Math.cos(a) * r) + ' ' + f2(cy + Math.sin(a) * r); }
    return d + 'Z';
  }

  function draw(res, seed, style) {
    var clean = style === 'clean', K = style === 'pen' ? 0.76 : clean ? 0.9 : 1, crayon = style === 'crayon';
    var enc = res.enc, n = enc.n, mod = res.mod, Q = 3, rnd = rng32(seed * 7919 + 13), prims = [], used = new Uint8Array(n * n), i;
    function jit(a) { var r = (rnd() - 0.5) * 2 * a; return clean ? 0 : r; }
    function poly(pts, closed) { var d = ''; pts.forEach(function (p, i) { d += (i ? 'L' : 'M') + f2(p[0]) + ' ' + f2(p[1]); }); return d + (closed ? 'Z' : ''); }
    function pt(x, y, a) { return [x + 0.5 + Q + jit(a), y + 0.5 + Q + jit(a)]; }
    var col = 0, dn = 0; /* colour slot: 0 = main ink, 1+ = accents */
    function stroke(d, w) { prims.push({ d: d, w: w, c: col }); }
    /* a drawn line through cell centres; crayon lays three thin wobbly passes over each other */
    function line(cells, w, amp) {
      var m = cells.length, closed = m > 3 && cells[0][0] === cells[m - 1][0] && cells[0][1] === cells[m - 1][1];
      for (var pass = 0; pass < (crayon ? 3 : 1); pass++) {
        var pts = cells.map(function (p) { return pt(p[0], p[1], crayon ? 0.09 : amp); });
        if (closed) pts[m - 1] = pts[0];
        stroke(clean ? poly(closed ? pts.slice(0, m - 1) : pts, closed) : smooth(pts, closed), crayon ? w * 0.6 : w * K);
      }
    }
    function fill(d) { prims.push({ d: d, w: 0, c: col }); }
    [[0, 0], [0, n - 7], [n - 7, 0]].forEach(function (p) {
      var x = p[1] + Q, y = p[0] + Q;
      stroke(rrect(x + 0.5, y + 0.5, 6, 6, 0.9), 1);
      fill(rrect(x + 2, y + 2, 3, 3, 0.75));
      for (var r = 0; r < 7; r++) for (var c = 0; c < 7; c++) used[(p[0] + r) * n + p[1] + c] = 1;
    });
    for (i = 0; i < n * n; i++) {
      if (enc.kind[i] !== K_ALIGN) continue;
      used[i] = 1;
      var r0 = Math.floor(i / n), c0 = i % n;
      if (mod[i] && r0 > 0 && c0 > 0 && enc.kind[i - 1] === K_ALIGN && enc.kind[i + 1] === K_ALIGN && !mod[i - 1] && !mod[i + 1] && !mod[i - n] && !mod[i + n]) {
        stroke(rrect(c0 - 2 + 0.5 + Q, r0 - 2 + 0.5 + Q, 4, 4, 0.7), 0.86);
        fill(circle(c0 + 0.5 + Q, r0 + 0.5 + Q, 0.44));
      }
    }
    if (res.img) for (var gy = 0; gy < res.img.m; gy++) for (var gx = 0; gx < res.img.m; gx++) used[(res.img.y + gy) * n + res.img.x + gx] = 1;
    /* letters and doodles, only where the module really is dark */
    res.items.forEach(function (it) {
      var w = it.kind === 'text' ? 0.66 : 0.6;
      col = it.kind === 'text' ? 0 : 1 + dn++;
      if (it.kind === 'doodle') {
        /* inside of the shape, for the second colour: drawn first so the outline sits on top */
        var fd = '';
        it.shape.strokes.forEach(function (st, si) {
          var m = st.length, closed = m > 3 && st[0][0] === st[m - 1][0] && st[0][1] === st[m - 1][1];
          if (!closed && it.f.indexOf(si) < 0) return;
          for (var z = 0; z < m; z++) if (!mod[(st[z][1] + it.y) * n + st[z][0] + it.x]) return;
          var pts = st.map(function (p) { return [p[0] + it.x + 0.5 + Q, p[1] + it.y + 0.5 + Q]; });
          fd += clean ? poly(pts, true) : smooth(pts, closed) + 'Z';
        });
        if (fd) prims.push({ d: fd, w: 0, c: -1 });
      }
      it.shape.strokes.forEach(function (st) {
        var run = [], flush = function () {
          if (run.length === 1) fill(circle(run[0][0] + 0.5 + Q, run[0][1] + 0.5 + Q, w * 0.56 * (K < 1 ? 0.88 : 1)));
          else if (run.length > 1) line(run, w, 0.06);
          run = [];
        };
        st.forEach(function (p) {
          var x = p[0] + it.x, y = p[1] + it.y, id = y * n + x;
          if (mod[id]) { run.push([x, y]); used[id] = 1; } else flush();
        });
        flush();
      });
    });
    col = 0;
    /* everything else: wiggles, dots, hearts and stars */
    var S = new Uint8Array(n * n), left = 0;
    for (i = 0; i < n * n; i++) if (mod[i] && !used[i]) { S[i] = 1; left++; }
    function nb4(id) {
      var r = Math.floor(id / n), c = id % n, out = [];
      if (c + 1 < n && S[id + 1]) out.push(id + 1);
      if (r + 1 < n && S[id + n]) out.push(id + n);
      if (c > 0 && S[id - 1]) out.push(id - 1);
      if (r > 0 && S[id - n]) out.push(id - n);
      return out;
    }
    var paths = [];
    while (left > 0) {
      var start = -1, bd = 9;
      for (i = 0; i < n * n; i++) if (S[i]) { var dg = nb4(i).length; if (dg < bd) { bd = dg; start = i; if (!dg) break; } }
      var path = [start], cur = start, maxLen = 3 + Math.floor(rnd() * 5), prev = 0;
      S[start] = 0; left--;
      while (path.length < maxLen) {
        var nb = nb4(cur); if (!nb.length) break;
        var nxt = -1;
        if (prev && S[cur + prev] && nb.indexOf(cur + prev) >= 0 && rnd() < 0.55) nxt = cur + prev;
        else { var bdeg = 9; nb.forEach(function (o) { S[o] = 0; var d2 = nb4(o).length; S[o] = 1; if (d2 < bdeg) { bdeg = d2; nxt = o; } }); }
        prev = nxt - cur; cur = nxt; path.push(cur); S[cur] = 0; left--;
      }
      paths.push(path);
    }
    paths.forEach(function (path) {
      var r = Math.floor(path[0] / n), c = path[0] % n;
      if (path.length > 1) { line(path.map(function (id) { return [id % n, Math.floor(id / n)]; }), 0.54, 0.07); return; }
      var crowded = false;
      for (var dy = -1; dy <= 1; dy++) for (var dx = -1; dx <= 1; dx++) {
        if (!dx && !dy) continue;
        var x = c + dx, y = r + dy;
        if (x >= 0 && y >= 0 && x < n && y < n && mod[y * n + x]) crowded = true;
      }
      var cx = c + 0.5 + Q, cy = r + 0.5 + Q, pick = rnd();
      if (crowded) { fill(circle(cx + jit(0.03), cy + jit(0.03), K < 1 ? 0.3 : 0.34)); return; }
      col = 1 + Math.floor(rnd() * 12);
      if (pick < 0.45) fill(heart(cx, cy, 1.02));
      else if (pick < 0.7) fill(star(cx, cy, 0.56, jit(0.3)));
      else fill(circle(cx, cy, 0.36));
      col = 0;
    });
    return { prims: prims, size: n + 2 * Q, image: res.img ? { x: res.img.x + Q, y: res.img.y + Q, m: res.img.m } : null };
  }

  /* deco: {frame, caption, font, fontSize (module units), border (modules of artwork showing around the card)}
     x: {fill: colour inside doodles, image: {el, href} centre picture, back: {el, href, wash: bool} artwork behind}
     paper null = transparent */
  function geom(pic, deco) {
    var pad = deco && deco.frame ? 1.6 : 0, cap = deco && deco.caption ? 4.6 : 0, B = deco && deco.border ? deco.border : 0;
    var pw = pic.size + 2 * pad, ph = pic.size + 2 * pad + cap;
    return { W: pw + 2 * B, H: ph + 2 * B, pw: pw, ph: ph, B: B, pad: pad, capY: pad + pic.size + 1.5 };
  }
  function esc(t) { return String(t).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;').replace(/'/g, '&#39;'); }
  function inkAt(ink, c) { if (typeof ink === 'string') return ink; return !c || ink.length < 2 ? ink[0] : ink[1 + (c - 1) % (ink.length - 1)]; }
  function opts(x) { return typeof x === 'string' ? { fill: x } : x || {}; }
  function toSVG(pic, ink, paper, deco, x) {
    x = opts(x);
    var g = geom(pic, deco), main = inkAt(ink, 0), plate = paper || '#ffffff';
    var s = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ' + f2(g.W) + ' ' + f2(g.H) + '" width="' + Math.round(g.W * 24) + '" height="' + Math.round(g.H * 24) + '">';
    if (paper) s += '<rect width="100%" height="100%" fill="' + esc(paper) + '"/>';
    if (x.back && x.back.href) s += '<image href="' + esc(x.back.href) + '" x="0" y="0" width="' + f2(g.W) + '" height="' + f2(g.H) + '" preserveAspectRatio="xMidYMid slice"' + (x.back.wash ? ' opacity="0.22"' : '') + '/>';
    s += '<g transform="translate(' + f2(g.B) + ' ' + f2(g.B) + ')">';
    if (g.B) s += '<path d="' + rrect(0, 0, g.pw, g.ph, 2) + '" fill="' + esc(plate) + '"/>';
    if (deco && deco.frame) s += '<path d="' + rrect(0.55, 0.55, g.pw - 1.1, g.ph - 1.1, 2.6) + '" fill="none" stroke="' + esc(main) + '" stroke-width="0.5"/>';
    if (deco && deco.caption) s += '<text x="' + f2(g.pw / 2) + '" y="' + f2(g.capY) + '" text-anchor="middle" dominant-baseline="central" font-family="' + esc(deco.font || 'sans-serif') + '" font-weight="700" font-size="' + f2(deco.fontSize || 2.4) + '" fill="' + esc(main) + '">' + esc(deco.caption) + '</text>';
    s += '<g transform="translate(' + f2(g.pad) + ' ' + f2(g.pad) + ')" stroke-linecap="round" stroke-linejoin="round">';
    pic.prims.forEach(function (p) {
      if (p.c < 0) { if (x.fill) s += '<path d="' + p.d + '" fill-rule="evenodd" fill="' + esc(x.fill) + '"/>'; return; }
      var k = esc(inkAt(ink, p.c));
      s += p.w ? '<path d="' + p.d + '" fill="none" stroke="' + k + '" stroke-width="' + f2(p.w) + '"/>' : '<path d="' + p.d + '" fill="' + k + '"/>';
    });
    if (pic.image && x.image && x.image.href) {
      if (!x.back || !x.back.wash) s += '<rect x="' + pic.image.x + '" y="' + pic.image.y + '" width="' + pic.image.m + '" height="' + pic.image.m + '" fill="' + esc(plate) + '"/>';
      s += '<image href="' + esc(x.image.href) + '" x="' + pic.image.x + '" y="' + pic.image.y + '" width="' + pic.image.m + '" height="' + pic.image.m + '" preserveAspectRatio="xMidYMid meet"/>';
    }
    return s + '</g></g></svg>';
  }
  function fit(el, bx, by, bw, bh, cover) {
    var iw = el.naturalWidth || el.width, ih = el.naturalHeight || el.height, k = cover ? Math.max(bw / iw, bh / ih) : Math.min(bw / iw, bh / ih);
    return [bx + (bw - iw * k) / 2, by + (bh - ih * k) / 2, iw * k, ih * k];
  }
  function paint(ctx, pic, px, ink, paper, deco, x) {
    x = opts(x);
    var g = geom(pic, deco), main = inkAt(ink, 0), plate = paper || '#ffffff', r;
    ctx.save();
    if (paper) { ctx.fillStyle = paper; ctx.fillRect(0, 0, Math.ceil(g.W * px), Math.ceil(g.H * px)); }
    if (x.back && x.back.el) {
      r = fit(x.back.el, 0, 0, g.W * px, g.H * px, true);
      ctx.save(); ctx.beginPath(); ctx.rect(0, 0, g.W * px, g.H * px); ctx.clip();
      if (x.back.wash) ctx.globalAlpha = 0.22;
      ctx.drawImage(x.back.el, r[0], r[1], r[2], r[3]); ctx.restore();
    }
    ctx.translate(g.B * px, g.B * px);
    ctx.lineCap = 'round'; ctx.lineJoin = 'round'; ctx.strokeStyle = main; ctx.fillStyle = main;
    if (g.B) { ctx.save(); ctx.scale(px, px); ctx.fillStyle = plate; ctx.fill(new Path2D(rrect(0, 0, g.pw, g.ph, 2))); ctx.restore(); }
    if (deco && deco.caption) {
      ctx.font = '700 ' + ((deco.fontSize || 2.4) * px) + 'px ' + (deco.font || 'sans-serif');
      ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      ctx.fillText(deco.caption, g.pw * px / 2, g.capY * px);
    }
    ctx.scale(px, px);
    if (deco && deco.frame) { ctx.lineWidth = 0.5; ctx.stroke(new Path2D(rrect(0.55, 0.55, g.pw - 1.1, g.ph - 1.1, 2.6))); }
    ctx.translate(g.pad, g.pad);
    pic.prims.forEach(function (p) {
      var path = new Path2D(p.d);
      if (p.c < 0) { if (x.fill) { ctx.fillStyle = x.fill; ctx.fill(path, 'evenodd'); } return; }
      var k = inkAt(ink, p.c);
      if (p.w) { ctx.strokeStyle = k; ctx.lineWidth = p.w; ctx.stroke(path); } else { ctx.fillStyle = k; ctx.fill(path); }
    });
    if (pic.image && x.image && x.image.el) {
      if (!x.back || !x.back.wash) { ctx.fillStyle = plate; ctx.fillRect(pic.image.x, pic.image.y, pic.image.m, pic.image.m); }
      r = fit(x.image.el, pic.image.x, pic.image.y, pic.image.m, pic.image.m, false);
      ctx.drawImage(x.image.el, r[0], r[1], r[2], r[3]);
    }
    ctx.restore();
  }

  function generate(opt) {
    var res = compose(opt.url, opt.message || '', opt.seed || 1, opt.doodles, opt.big, opt.image), pic = draw(res, opt.seed || 1, opt.style);
    return { version: res.enc.v, n: res.enc.n, modules: res.mod, items: res.items, warn: res.warn, gaps: res.gaps, text: res.text, placedText: res.placedText, risk: res.risk, pic: pic };
  }

  var api = { generate: generate, toSVG: toSVG, paint: paint, geom: geom, FONT: FONT, DOODLES: DOODLES, cleanMessage: cleanMessage, _lineShape: lineShape };
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.DoodleQR = api;
})(typeof window !== 'undefined' ? window : this);
