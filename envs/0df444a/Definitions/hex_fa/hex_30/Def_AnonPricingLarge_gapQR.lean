-- Prove2me | Definitions.hex_fa.hex_30.Def_AnonPricingLarge_gapQR
-- name    : AnonPricingLarge_gapQR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:17.79723+00:00
-- url     : https://prove2.me/theorems/fa307b2f-ee6d-55ad-bd08-b7687268ac08
-- title:
--   Worst-case gap $G(k)$ over quasi-regular instances, no large market assumption
-- statement:
--   $G(k)=\sup\mathrm{OPT}_k(F)/\mathrm{AP}_k(F)$ (in $[0,\infty]$) over all finite instances of quasi-regular value distributions with $0<\mathrm{AP}_k(F)$ and $\mathrm{OPT}_k(F)<\infty$: the "worst case gap between the optimal revenue and uniform pricing" of Corollary 1.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Corollary 1, p. 7

import Mathlib
import Definitions.hex_c2.hex_de.Def_QuerySampleRev_Supplement_IsQuasiRegular
import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
import Definitions.hex_1c.hex_ba.Def_AnonPricingLarge_AP

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Worst-case gap between the optimal revenue and uniform pricing, without the large market assumption.**
Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Corollary 1, p. 7: "For any quasi-regular distribution over values, the worst case gap
between the optimal revenue and uniform pricing is `Θ(log k)`."

`gapQR k` is the supremum of `OPT_k(F)/AP_k(F)` over all finite instances of quasi-regular value distributions on
`[0, ∞)` with `0 < AP_k(F)` and `OPT_k(F) < ∞` (uniform pricing is anonymous pricing, `AP`).

**Formalization Note.** Supremum in `[0, ∞]`; the nondegeneracy conditions exclude the undefined ratios
`·/0` and `∞/∞`. Quasi-regularity is the density-free form (see `worstRatio`). -/
noncomputable def gapQR (k : ℕ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ)
    (_ : (∀ i, IsValueLaw (F i : Measure ℝ)) ∧
      (∀ i, QuerySampleRev.Supplement.IsQuasiRegular (F i : Measure ℝ)) ∧
      0 < AP k F ∧ OPT k F < ⊤),
    OPT k F / AP k F

end AnonPricingLarge


