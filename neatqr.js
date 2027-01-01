/* 工整風格：拿 doodleqr.js 排好的格子，改用規律的圖形畫（不手抖）。不改動任何格子的黑白，所以內容不變。
   NeatQR.draw(g, style) 回傳和 DoodleQR 一樣格式的 pic，可直接交給 DoodleQR.paint／toSVG。 */
(function (root) {
  'use strict';
  var Q = 3; /* 四周留白，和 doodleqr.js 相同 */
  /* line：字和塗鴉改畫成俐落線條（only：只有字）；eye：定位框圓角；數字越大越圓 */
  var STYLES = {
    dots:  { line: 0.8, eye: 'round' },
    soft:  { line: 0.96, eye: 2 },
    grid:  { line: 0.84, eye: 0 },
    bars:  { line: 0.8, eye: 1.5 },
    tiles: { line: 0.82, only: 'text', eye: 0.7 }
  };
  var ALIGN = { 5: 30, 6: 34, 7: 22, 8: 24, 9: 26 };

  function f(x) { return (Math.round(x * 1000) / 1000).toString(); }
  function circle(cx, cy, r) { return 'M' + f(cx - r) + ' ' + f(cy) + 'a' + f(r) + ' ' + f(r) + ' 0 1 0 ' + f(2 * r) + ' 0a' + f(r) + ' ' + f(r) + ' 0 1 0 ' + f(-2 * r) + ' 0Z'; }
  /* 四個角可以各自給圓角：左上、右上、右下、左下 */
  function box(x, y, w, h, a, b, c, d) {
    function arc(r, dx, dy) { return r ? 'a' + f(r) + ' ' + f(r) + ' 0 0 1 ' + f(dx) + ' ' + f(dy) : ''; }
    return 'M' + f(x + a) + ' ' + f(y) + 'H' + f(x + w - b) + arc(b, b, b) + 'V' + f(y + h - c) + arc(c, -c, c) + 'H' + f(x + d) + arc(d, -d, -d) + 'V' + f(y + a) + arc(a, a, -a) + 'Z';
  }
  function rbox(x, y, w, h, r) { return box(x, y, w, h, r, r, r, r); }

  function draw(g, style, font) {
    var S = STYLES[style], n = g.n, mod = g.modules, prims = [], skip = new Uint8Array(n * n), slot = new Uint8Array(n * n), i, r, c;
    function at(x, y) { return x >= 0 && y >= 0 && x < n && y < n && mod[y * n + x] && !skip[y * n + x]; }
    function fill(d, k) { if (d) prims.push({ d: d, w: 0, c: k || 0 }); }
    function stroke(d, w, k) { prims.push({ d: d, w: w, c: k || 0 }); }
    function hold(x, y, m) { for (var b = 0; b < m; b++) for (var a = 0; a < m; a++) skip[(y + b) * n + x + a] = 1; }
    /* 空心框用兩個方框挖空，方角才會是直角 */
    function ring(x, y, m, e) {
      if (e === 'round') { stroke(circle(x + m / 2, y + m / 2, (m - 1) / 2), 1); return; }
      var o = Math.min(e, m / 2), h = Math.max(0, o - 1), X = x + 1, Y = y + 1, k = m - 2;
      var inner = h ? 'M' + f(X + h) + ' ' + f(Y) + 'a' + f(h) + ' ' + f(h) + ' 0 0 0 ' + f(-h) + ' ' + f(h) + 'V' + f(Y + k - h) + 'a' + f(h) + ' ' + f(h) + ' 0 0 0 ' + f(h) + ' ' + f(h) + 'H' + f(X + k - h) + 'a' + f(h) + ' ' + f(h) + ' 0 0 0 ' + f(h) + ' ' + f(-h) + 'V' + f(Y + h) + 'a' + f(h) + ' ' + f(h) + ' 0 0 0 ' + f(-h) + ' ' + f(-h) + 'Z'
        : 'M' + f(X) + ' ' + f(Y) + 'V' + f(Y + k) + 'H' + f(X + k) + 'V' + f(Y) + 'Z';
      fill(rbox(x, y, m, m, o) + inner);
    }
    /* 三個定位框和右下的小定位框 */
    [[0, 0], [n - 7, 0], [0, n - 7]].forEach(function (p) {
      var x = p[0] + Q, y = p[1] + Q;
      ring(x, y, 7, S.eye);
      fill(S.eye === 'round' ? circle(x + 3.5, y + 3.5, 1.5) : rbox(x + 2, y + 2, 3, 3, Math.min(1.1, S.eye * 0.55)));
      hold(p[0], p[1], 7);
    });
    var first = ALIGN[(n - 17) / 4], pos = [6];
    for (i = first; i <= n - 7; i += first - 6) pos.push(i);
    var img = g.pic.image;
    pos.forEach(function (cy) { pos.forEach(function (cx) {
      if ((cx === 6 && (cy === 6 || cy === n - 7)) || (cy === 6 && cx === n - 7)) return;
      if (cx === 6 || cy === 6) return; /* 壓在時序線上的照一般格子畫 */
      if (img && cx + 2 >= img.x - Q && cx - 2 < img.x - Q + img.m && cy + 2 >= img.y - Q && cy - 2 < img.y - Q + img.m) return;
      ring(cx - 2 + Q, cy - 2 + Q, 5, S.eye === 'round' ? 'round' : Math.min(1.5, S.eye));
      fill(S.eye === 'round' ? circle(cx + 0.5 + Q, cy + 0.5 + Q, 0.5) : rbox(cx + Q, cy + Q, 1, 1, Math.min(0.4, S.eye * 0.3)));
      hold(cx - 2, cy - 2, 5);
    }); });
    if (img) hold(img.x - Q, img.y - Q, img.m);

    /* 字和塗鴉 */
    var dn = 0;
    g.items.forEach(function (it) {
      if (it.kind === 'text' && font && root.TypeQR && root.TypeQR.FONTS[font]) { /* 印刷風的字由 typeqr.js 畫 */
        fill(root.TypeQR.textPath(g, it, font));
        it.shape.cells.forEach(function (p) { skip[(p[1] + it.y) * n + p[0] + it.x] = 1; });
        return;
      }
      var k = it.kind === 'text' ? 0 : 1 + dn++, inside = '';
      function dark(p) { return mod[(p[1] + it.y) * n + p[0] + it.x]; }
      function xy(p) { return f(p[0] + it.x + 0.5 + Q) + ' ' + f(p[1] + it.y + 0.5 + Q); }
      it.shape.strokes.forEach(function (st, si) {
        var m = st.length, closed = m > 3 && st[0][0] === st[m - 1][0] && st[0][1] === st[m - 1][1];
        if (it.kind === 'doodle' && (closed || it.f.indexOf(si) >= 0) && st.every(dark)) inside += 'M' + st.map(xy).join('L') + 'Z';
        st.forEach(function (p) { if (dark(p)) slot[(p[1] + it.y) * n + p[0] + it.x] = k; });
      });
      if (inside) prims.push({ d: inside, w: 0, c: -1 });
      if (S.only && it.kind !== S.only) return;
      it.shape.strokes.forEach(function (st) {
        var run = [], m = st.length;
        function flush() {
          if (run.length === 1) fill(circle(run[0][0] + it.x + 0.5 + Q, run[0][1] + it.y + 0.5 + Q, S.line * 0.56), k);
          else if (run.length) {
            var loop = run.length === m && m > 3 && st[0][0] === st[m - 1][0] && st[0][1] === st[m - 1][1];
            stroke('M' + (loop ? run.slice(0, -1) : run).map(xy).join('L') + (loop ? 'Z' : ''), S.line, k);
          }
          run = [];
        }
        st.forEach(function (p) { if (dark(p)) run.push(p); else flush(); });
        flush();
      });
      it.shape.cells.forEach(function (p) { if (dark(p)) skip[(p[1] + it.y) * n + p[0] + it.x] = 1; });
    });

    /* 其餘格子：同顏色的併成一條路徑 */
    var out = {};
    function put(k, d) { out[k] = (out[k] || '') + d; }
    for (r = 0; r < n; r++) for (c = 0; c < n; c++) {
      if (!at(c, r)) continue;
      var x = c + Q, y = r + Q, k = slot[r * n + c];
      if (style === 'dots') put(k, circle(x + 0.5, y + 0.5, 0.41));
      else if (style === 'tiles') put(k, rbox(x + 0.06, y + 0.06, 0.88, 0.88, 0.16));
      else if (style === 'bars') {
        if (at(c, r - 1)) continue;
        for (i = 1; at(c, r + i); i++);
        put(0, rbox(x + 0.11, y + 0.07, 0.78, i - 0.14, 0.39));
      } else {
        var U = at(c, r - 1), D = at(c, r + 1), L = at(c - 1, r), R = at(c + 1, r), e = 0.02;
        if (style === 'grid') put(k, rbox(x, y, 1 + (R ? e : 0), 1 + (D ? e : 0), 0));
        else {
          var q = 0.5, v = 0.26;
          put(k, box(x, y, 1 + (R ? e : 0), 1 + (D ? e : 0), U || L ? 0 : q, U || R ? 0 : q, D || R ? 0 : q, D || L ? 0 : q));
          /* 內凹的角補一點弧度，看起來像連在一起的水滴 */
          if (D && R && !at(c + 1, r + 1)) put(k, 'M' + f(x + 1) + ' ' + f(y + 1) + 'h' + v + 'a' + v + ' ' + v + ' 0 0 0 ' + -v + ' ' + v + 'Z');
          if (D && L && !at(c - 1, r + 1)) put(k, 'M' + f(x) + ' ' + f(y + 1) + 'v' + v + 'a' + v + ' ' + v + ' 0 0 0 ' + -v + ' ' + -v + 'Z');
          if (U && R && !at(c + 1, r - 1)) put(k, 'M' + f(x + 1) + ' ' + f(y) + 'v' + -v + 'a' + v + ' ' + v + ' 0 0 0 ' + v + ' ' + v + 'Z');
          if (U && L && !at(c - 1, r - 1)) put(k, 'M' + f(x) + ' ' + f(y) + 'h' + -v + 'a' + v + ' ' + v + ' 0 0 0 ' + v + ' ' + -v + 'Z');
        }
      }
    }
    Object.keys(out).forEach(function (k) { fill(out[k], +k); });
    return { prims: prims, size: g.pic.size, image: img };
  }

  var api = { draw: draw, STYLES: STYLES };
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.NeatQR = api;
})(typeof window !== 'undefined' ? window : this);
