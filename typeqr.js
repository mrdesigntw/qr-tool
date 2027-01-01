/* 圖案裡的字：手寫以外的字體。
   TypeQR.wrap(font, fn)：產生 QR 時暫時換上這套字形（只有「方塊」需要）。
   TypeQR.apply(g, font, neat)：把 pic 裡的字換成這套字體。只畫在原本就是黑格的位置，所以不影響掃描。 */
(function (root) {
  'use strict';
  var Q = 3;
  /* a、b：筆尖的半寬、半高。襯線的直粗橫細就是這樣來的 */
  var FONTS = { round: { a: 0.41, b: 0.41 }, serif: { a: 0.45, b: 0.27, serif: true }, block: { a: 0.43, b: 0.43, square: true } };
  /* 這些字的斜角其實是圓弧；其他字（M、N、V、K…）的斜線要維持直線 */
  var CURVY = 'BCDGJOPQRSUabcdefghjlmnopqrstuy0235689?';

  var BLOCK = {
    A: [3, [[0, 5], [0, 0], [2, 0], [2, 5]], [[0, 3], [2, 3]]], C: [3, [[2, 0], [0, 0], [0, 5], [2, 5]]],
    G: [3, [[2, 0], [0, 0], [0, 5], [2, 5], [2, 3], [1, 3]]], J: [3, [[2, 0], [2, 5], [0, 5], [0, 4]]], O: [3, [[0, 0], [2, 0], [2, 5], [0, 5], [0, 0]]],
    P: [3, [[0, 5], [0, 0], [2, 0], [2, 3], [0, 3]]], R: [3, [[0, 5], [0, 0], [2, 0], [2, 3], [0, 3]], [[1, 3], [2, 4], [2, 5]]],
    S: [3, [[2, 0], [0, 0], [0, 2], [2, 2], [2, 5], [0, 5]]], U: [3, [[0, 0], [0, 5], [2, 5], [2, 0]]],
    0: [3, [[0, 0], [2, 0], [2, 5], [0, 5], [0, 0]]], 2: [3, [[0, 0], [2, 0], [2, 2], [0, 2], [0, 5], [2, 5]]], 3: [3, [[0, 0], [2, 0], [2, 5], [0, 5]], [[1, 2], [2, 2]]],
    5: [3, [[2, 0], [0, 0], [0, 2], [2, 2], [2, 5], [0, 5]]], 6: [3, [[2, 0], [0, 0], [0, 5], [2, 5], [2, 2], [0, 2]]], 7: [3, [[0, 0], [2, 0], [2, 5]]],
    8: [3, [[0, 0], [2, 0], [2, 5], [0, 5], [0, 0]], [[0, 2], [2, 2]]], 9: [3, [[2, 2], [0, 2], [0, 0], [2, 0], [2, 5], [0, 5]]]
  };
  function wrap(font, fn) {
    if (font !== 'block') return fn();
    var F = root.DoodleQR.FONT, keep = {}, k;
    for (k in F) keep[k] = F[k];
    for (k in BLOCK) F[k] = BLOCK[k];
    for (k in F) if (/^[a-z]$/.test(k)) F[k] = F[k.toUpperCase()]; /* 方塊字只有大寫 */
    try { return fn(); } finally { for (k in keep) F[k] = keep[k]; }
  }

  function f(x) { return (Math.round(x * 1000) / 1000).toString(); }
  function same(p, q) { return p[0] === q[0] && p[1] === q[1]; }
  function sign(v) { return v > 0 ? 1 : v < 0 ? -1 : 0; }

  /* 把一串格子收成轉折點 */
  function corners(run) {
    var out = [run[0]], i;
    for (i = 1; i < run.length - 1; i++) {
      var a = run[i - 1], b = run[i], c = run[i + 1];
      if (b[0] - a[0] !== c[0] - b[0] || b[1] - a[1] !== c[1] - b[1]) out.push(b);
    }
    if (run.length > 1) out.push(run[run.length - 1]);
    return out;
  }
  /* 轉折點 → 取樣後的線；curvy 時 45 度的斜角改成弧 */
  function flatten(v, curvy, closed) {
    var m = v.length, out = [v[0]], i;
    function dir(i) { var p = v[i], q = v[i + 1]; return [sign(q[0] - p[0]), sign(q[1] - p[1])]; }
    function diag(d) { return d[0] && d[1]; }
    function tangent(i, seg) { /* i：頂點；seg：現在這一段 */
      var other = i === seg ? (i > 0 ? i - 1 : closed ? m - 2 : -1) : (i < m - 1 ? i : closed ? 0 : -1), d = dir(seg);
      if (other < 0) return null;
      var o = dir(other);
      if (!diag(o)) return o[0] * d[0] + o[1] * d[1] > 0 ? o : null;
      var s = [o[0] + d[0], o[1] + d[1]];
      return s[0] && s[1] || (!s[0] && !s[1]) ? null : [sign(s[0]), sign(s[1])];
    }
    for (i = 0; i < m - 1; i++) {
      var p = v[i], q = v[i + 1], d = dir(i), L = Math.abs(q[0] - p[0]);
      if (!curvy || !diag(d)) { out.push(q); continue; }
      var t1 = tangent(i, i), t2 = tangent(i + 1, i);
      if (!t1 && !t2) { out.push(q); continue; }
      /* 一端是筆畫盡頭：另一端轉 90 度 */
      if (!t1) t1 = t2[0] ? [0, d[1]] : [d[0], 0];
      if (!t2) t2 = t1[0] ? [0, d[1]] : [d[0], 0];
      var h = L === 1 ? 0.52 : L * 0.3, c1 = [p[0] + t1[0] * h, p[1] + t1[1] * h], c2 = [q[0] - t2[0] * h, q[1] - t2[1] * h];
      for (var k = 1; k <= 8; k++) {
        var t = k / 8, u = 1 - t, A = u * u * u, B = 3 * u * u * t, C = 3 * u * t * t, D = t * t * t;
        out.push([A * p[0] + B * c1[0] + C * c2[0] + D * q[0], A * p[1] + B * c1[1] + C * c2[1] + D * q[1]]);
      }
    }
    return out;
  }
  function quad(a, b, c, d) { /* 固定同一個方向，重疊處才不會挖空 */
    var area = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]), p = area > 0 ? [a, b, c, d] : [a, d, c, b];
    return 'M' + p.map(function (x) { return f(x[0]) + ' ' + f(x[1]); }).join('L') + 'Z';
  }
  function rect(x, y, w, h) { return quad([x, y], [x + w, y], [x + w, y + h], [x, y + h]); }
  function oval(c, a, b) { return 'M' + f(c[0] - a) + ' ' + f(c[1]) + 'a' + f(a) + ' ' + f(b) + ' 0 1 1 ' + f(2 * a) + ' 0a' + f(a) + ' ' + f(b) + ' 0 1 1 ' + f(-2 * a) + ' 0Z'; }
  function nib(c, F) { return F.square ? rect(c[0] - F.a, c[1] - F.b, 2 * F.a, 2 * F.b) : oval(c, F.a, F.b); }
  /* 用筆尖沿著線拖過去的形狀 */
  function sweep(line, F) {
    var d = nib(line[0], F), i;
    for (i = 1; i < line.length; i++) {
      var p = line[i - 1], q = line[i], dx = q[0] - p[0], dy = q[1] - p[1], len = Math.sqrt(dx * dx + dy * dy);
      if (!len) continue;
      var nx = -dy / len, ny = dx / len, o;
      if (F.square) o = [(sign(nx) || 0) * F.a, (sign(ny) || 0) * F.b];
      else { var k = Math.sqrt(F.a * F.a * nx * nx + F.b * F.b * ny * ny); o = [F.a * F.a * nx / k, F.b * F.b * ny / k]; }
      d += quad([p[0] + o[0], p[1] + o[1]], [q[0] + o[0], q[1] + o[1]], [q[0] - o[0], q[1] - o[1]], [p[0] - o[0], p[1] - o[1]]) + nib(q, F);
    }
    return d;
  }

  /* 每一筆屬於哪個字 */
  function letters(text) {
    var out = [];
    Array.from(text).forEach(function (ch) { if (ch !== ' ') for (var i = 1; i < root.DoodleQR.FONT[ch].length; i++) out.push(ch); });
    return out;
  }
  function textPath(g, it, font) {
    var F = FONTS[font], n = g.n, mod = g.modules, d = '', own = letters(it.shape.text), used = {};
    function dark(p) { return mod[(p[1] + it.y) * n + p[0] + it.x]; }
    function at(p) { return [p[0] + it.x + 0.5 + Q, p[1] + it.y + 0.5 + Q]; }
    it.shape.strokes.forEach(function (st) { st.forEach(function (p, i) { if (i && same(p, st[0]) && i === st.length - 1) return; var k = p[0] + ',' + p[1]; used[k] = (used[k] || 0) + 1; }); });
    function has(x, y) { return used[x + ',' + y]; }
    it.shape.strokes.forEach(function (st, si) {
      var curvy = CURVY.indexOf(own[si]) >= 0 && !F.square, run = [];
      function flush() {
        if (!run.length) return;
        if (run.length === 1) { d += F.square ? nib(at(run[0]), F) : oval(at(run[0]), 0.44, 0.44); run = []; return; }
        var closed = run.length === st.length && st.length > 3 && same(st[0], st[st.length - 1]);
        var v = corners(run);
        d += sweep(flatten(v, curvy, closed).map(at), F);
        if (own[si] === 'K' && v[0][0] === v[1][0] - 1 && v.length === 3) d += sweep([at([v[0][0] - 0.55, v[0][1] - 0.55]), at(v[0])], F); /* K 的腳接回直筆 */
        if (F.serif && /[A-Za-z0-9]/.test(own[si])) for (var i = 0; i < v.length - 1; i++) {
          var p = v[i], q = v[i + 1], len = Math.max(Math.abs(q[0] - p[0]), Math.abs(q[1] - p[1]));
          [[p, q, i === 0], [q, p, i === v.length - 2]].forEach(function (e) {
            var a = e[0], b = e[1], end = e[2] && !closed, up = sign(a[1] - b[1]), side = sign(a[0] - b[0]), c = at(a);
            if (up && side) { if (end && !curvy && !has(a[0], a[1] + up) && used[a[0] + ',' + a[1]] === 1) d += rect(c[0] - 0.68, c[1] + up * 0.27 - 0.13, 1.36, 0.26); return; }
            if (up && len >= 2 && !has(a[0], a[1] + up) && !has(a[0] - 1, a[1] + up) && !has(a[0] + 1, a[1] + up)) {
              /* 直筆的頭尾：盡頭兩邊都有襯線，直角轉彎只往外側 */
              var L = has(a[0] - 1, a[1]), R = has(a[0] + 1, a[1]);
              if (end || L || R) { var x0 = L && !end ? 0 : 0.72, x1 = R && !end ? 0 : 0.72; d += rect(c[0] - x0, c[1] + up * 0.27 - 0.13, x0 + x1, 0.26) + rect(c[0] - F.a, Math.min(c[1], c[1] + up * 0.4), 2 * F.a, 0.4); }
            } else if (side && end && len >= 1 && used[a[0] + ',' + a[1]] === 1 && !has(a[0], a[1] - 1) && !has(a[0], a[1] + 1)) {
              var top = !has(b[0], b[1] - 1) || !/[CGSEFTZ2357cs]/.test(own[si]) ? 0 : 0.2;
              d += rect(c[0] + side * 0.24 - 0.13, c[1] - 0.44 - top, 0.26, 0.88);
            }
          });
        }
        run = [];
      }
      st.forEach(function (p) { if (dark(p)) run.push(p); else flush(); });
      flush();
    });
    return d;
  }

  /* 手繪風的 pic 由 doodleqr.js 畫好，字接在定位框後面；算出有幾筆再換掉 */
  function apply(g, font, style) {
    if (!FONTS[font]) return g.pic;
    var items = g.items.filter(function (it) { return it.kind === 'text'; }), prims = g.pic.prims.slice(), n = g.n;
    if (!items.length) return g.pic;
    var d = items.map(function (it) { return textPath(g, it, font); }).join('');
    var from = 6 + 2 * (n < 45 ? 1 : 6), count = 0;
    items.forEach(function (it) { it.shape.strokes.forEach(function (st) {
      var len = 0, add = function () { if (len) count += len > 1 && style === 'crayon' ? 3 : 1; len = 0; };
      st.forEach(function (p) { if (g.modules[(p[1] + it.y) * n + p[0] + it.x]) len++; else add(); });
      add();
    }); });
    prims.splice(from, count, { d: d, w: 0, c: 0 });
    return { prims: prims, size: g.pic.size, image: g.pic.image };
  }
  var api = { FONTS: FONTS, wrap: wrap, apply: apply, textPath: textPath };
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.TypeQR = api;
})(typeof window !== 'undefined' ? window : this);
