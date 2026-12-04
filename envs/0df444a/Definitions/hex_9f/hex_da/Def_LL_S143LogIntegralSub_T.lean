-- Prove2me | Definitions.hex_9f.hex_da.Def_LL_S143LogIntegralSub_T
-- name    : LL_S143LogIntegralSub_T
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T21:27:37.758+00:00
-- url     : https://prove2.me/theorems/9fda61a7-4a80-523b-a011-75f2017ee8d3
-- title:
--   The alternating series $T(z)$
-- statement:
--   For real $z$, $T(z)=\sum_{h=0}^{\infty}\frac{2(-1)^h}{z^{h+1}(h+1)^2}$, the sum taken as an unconditional real sum, which is defined as $0$ when the series is not summable.

import Mathlib

namespace LL_S143LogIntegralSub

noncomputable section

open Real MeasureTheory

def T (z : ℝ) : ℝ := ∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)

end

end LL_S143LogIntegralSub


