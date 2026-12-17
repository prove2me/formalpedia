-- Prove2me | Definitions.hex_ea.hex_47.Def_AnonPricingLarge_V1
-- name    : AnonPricingLarge_V1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:13.250908+00:00
-- url     : https://prove2.me/theorems/ea476f50-8e95-5aa5-a684-74f097ffed26
-- title:
--   $V_1=2+\int_1^\infty(1-e^{-Q^*_1(x)})\,dx$, the value $\mathrm{OPT}(F^*(1))$
-- statement:
--   Section 3.4: $\mathrm{OPT}(F^*(1))=\int_0^{+\infty}(1-\Phi_1(x))dx+R(+\infty)=2+\int_1^{+\infty}(1-e^{-Q(x)})dx\approx2.4762$. Here
--   $$V_1=2+\int_1^\infty\big(1-e^{-Q^*_1(x)}\big)\,dx$$
--   with $Q^*_1$ the $k=1$ cumulative monopoly quantile ($Q^*_1(x)\sim x^{-2}/4$ at infinity, so the integral converges).
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 3.4, p. 17

import Mathlib
import Definitions.hex_5b.hex_2f.Def_AnonPricingLarge_QStar

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **`OPT(F*(1)) = 2 + ∫_1^∞ (1 − e^{−Q(x)}) dx`.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.4, p. 17: "the optimal revenue
`OPT(F*(1))` is given by `OPT(F*(1)) = ∫_0^{+∞} (1 − Φ_1(x)) dx + R(+∞) = 2 + ∫_1^{+∞} (1 − e^{−Q(x)}) dx ≈ 2.4762`."

`V1 = 2 + ∫_1^∞ (1 − e^{−Q*_1(x)}) dx`, with `Q*_1` the `k = 1` cumulative monopoly quantile.

**Formalization Note.** `Q*_1(x) = Σ_{t≥1} (t−1)/t² x^{−t} ∼ x^{−2}/4` at infinity, so the integrand is integrable on
`(1, ∞)` and the Bochner integral is the paper's integral. -/
noncomputable def V1 : ℝ := 2 + ∫ x in Set.Ioi (1 : ℝ), (1 - Real.exp (-QStar 1 x))

end AnonPricingLarge


