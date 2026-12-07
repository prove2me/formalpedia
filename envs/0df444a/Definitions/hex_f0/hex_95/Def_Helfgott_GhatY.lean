-- Prove2me | Definitions.hex_f0.hex_95.Def_Helfgott_GhatY
-- name    : Helfgott_GhatY
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-07T10:49:02.013094+00:00
-- url     : https://prove2.me/theorems/f0953977-bfc1-51a3-bbc6-765016822b09
-- title:
--   Minor-arc level functions: ghat g, g_x, h, Fr, Lg, R
-- statement:
--   Closed-form level functions used in the minor-arc assembly: $R_{x,t}$ from (3.3), $\digamma(r)$, $L_t$, $g_x(r)$, $h(z)$ and $\hat g(y,n)=1.398\max(g_y(n),h(y))+17(670/n)^3/3$.
-- source:
--   calr3/ternary-goldbach, PointwiseBound.lean (R), GBound.lean / LinftyLevels.lean (gx, hfun, ghatY)

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Helfgott

open Real

noncomputable def R (x t : ℝ) : ℝ :=
  0.27125 * Real.log (1 + Real.log (4 * t) /
    (2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))) + 0.41415

noncomputable def Fr (r : ℝ) : ℝ :=
  rexp eulerMascheroniConstant * Real.log (Real.log r) + 2.50637 / Real.log (Real.log r)

noncomputable def Lg (t : ℝ) : ℝ :=
  Fr (t / 2) * (13 / 4 * Real.log t + 7.82) + 13.66 * Real.log t + 37.55

noncomputable def gx (x r : ℝ) : ℝ :=
  ((R x (2 * r) * Real.log (2 * r) + 0.8764) * √(Fr r) + 2.511) / √(2 * r) + Lg (2 * r) / r +
    3.8 * x ^ (-1 / 6 : ℝ)

noncomputable def hfun (z : ℝ) : ℝ :=
  0.276 * z ^ (-1 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) + 1234 * z ^ (-1 / 3 : ℝ) * Real.log z

noncomputable def ghatY (y n : ℝ) : ℝ :=
  1.398 * max (gx y n) (hfun y) + 17 * (670 / n) ^ 3 / 3

end Helfgott


