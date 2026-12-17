-- Prove2me | Definitions.hex_5b.hex_2f.Def_AnonPricingLarge_QStar
-- name    : AnonPricingLarge_QStar
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:54:17.013294+00:00
-- url     : https://prove2.me/theorems/5b2f0ca5-dbba-5583-9ca8-704a9f48e001
-- title:
--   Cumulative monopoly quantile $Q^*_k(x)=\int_x^\infty -R^{*\prime}_k(z)/z\,dz$
-- statement:
--   Equation (2): $Q(x)=\int_x^{+\infty}\frac{-R'(z)}{z}dz$. Integrating by parts with $R=z\lambda^*$ and $\lambda^*(z)\to0$ (as the paper does on p. 18 for $k=2$) gives
--   $$Q^*_k(x)=\lambda^*_k(x)-\int_x^\infty\frac{\lambda^*_k(z)}{z}\,dz,$$
--   which is the Lean definition. $\lambda^*_k(z)\sim1/z$ at infinity, so the integral converges.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 3.2, equation (2), p. 11; p. 18

import Mathlib
import Definitions.hex_c3.hex_0a.Def_AnonPricingLarge_lamStar

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Cumulative monopoly quantile `Q(x)` of the worst case.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.2, equation (2),
p. 11: "the cumulative monopoly quantile function `Q(x)` can also be pinned down as `Q(x) = ∫_x^{+∞} −R'(z)/z dz`."

`QStar k x = λ*_k(x) − ∫_x^∞ λ*_k(z)/z dz`.

**Formalization Note.** This is (2) integrated by parts, exactly as the paper does on p. 18 (case `k = 2`:
"`Q = ∫_x^{+∞} (−R'(z))/z dz = … = (−ln D_1) − ∫_x^{+∞} (−ln D_1)/z dz`"): with `R = z·λ*`,
`−R'(z)/z = −λ*(z)/z − λ*'(z)` and `λ*(z) → 0` as `z → ∞`. `λ*_k` is smooth and decreasing on `(1/k, ∞)` with
`λ*_k(z) ∼ 1/z`, so the integral converges and the identity holds for every `x > 1/k`; the derivative-free form
avoids Lean's convention `deriv f x = 0` at non-differentiable points. -/
noncomputable def QStar (k : ℕ) (x : ℝ) : ℝ :=
  lamStar k x - ∫ z in Set.Ioi x, lamStar k z / z

end AnonPricingLarge


