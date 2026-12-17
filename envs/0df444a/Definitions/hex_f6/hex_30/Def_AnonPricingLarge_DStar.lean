-- Prove2me | Definitions.hex_f6.hex_30.Def_AnonPricingLarge_DStar
-- name    : AnonPricingLarge_DStar
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:54:01.619399+00:00
-- url     : https://prove2.me/theorems/f6307be0-52a3-53b3-9a66-532aa4ac9e03
-- title:
--   First-order statistic $D^*_k(x)=e^{-\lambda^*_k(x)}$ of the worst case
-- statement:
--   $D^*_k(x)=e^{-\lambda^*_k(x)}\in(0,1)$ for $x>1/k$: the solution $D_1(x)$ of equation (7).
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Lemma 5, equation (7), p. 14

import Mathlib
import Definitions.hex_c3.hex_0a.Def_AnonPricingLarge_lamStar

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **First-order statistic `D_1(x)` of the worst case.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Lemma 5, (7), p. 14, and Section
3.4, p. 17 (`D_1(x) = 1 − 1/x` for `k = 1`).

`DStar k x = e^{−λ*_k(x)}`, the solution `D_1(x) ∈ (0, 1)` of (7) for `x > 1/k`. -/
noncomputable def DStar (k : ℕ) (x : ℝ) : ℝ := Real.exp (-lamStar k x)

end AnonPricingLarge


