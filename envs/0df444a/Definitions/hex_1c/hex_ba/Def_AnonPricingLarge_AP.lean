-- Prove2me | Definitions.hex_1c.hex_ba.Def_AnonPricingLarge_AP
-- name    : AnonPricingLarge_AP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:53:01.986388+00:00
-- url     : https://prove2.me/theorems/1cbaee1d-1937-5710-8744-401517e63ce1
-- title:
--   Optimal anonymous-pricing revenue $\mathrm{AP}(F)=\max_p\mathrm{AP}(p,F)$
-- statement:
--   $\mathrm{AP}(F)=\max_p\mathrm{AP}(p,F)$ (Section 2), the supremum over prices $p\ge0$ in $[0,\infty]$. "Uniform pricing" in Proposition 1 and Corollary 1 is the same mechanism.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 2, p. 5

import Mathlib
import Definitions.hex_21.hex_74.Def_AnonPricingLarge_apRevenue

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Optimal anonymous-pricing revenue `AP(F)`.** Jin and Li, *Anonymous Pricing in Large Markets*,
arXiv:2601.16488v1, Section 2, p. 5: "We use … `AP(F) = max_p AP(p, F)` to denote the optimal revenue that can be
attained from the family of … anonymous pricing mechanisms." "Uniform pricing" (Proposition 1, Corollary 1,
p. 7) is the same mechanism.

**Formalization Note.** `max_p` is a supremum over prices `p ≥ 0`, in `[0, ∞]`. -/
noncomputable def AP {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ⨆ (p : ℝ) (_ : 0 ≤ p), apRevenue k F p

end AnonPricingLarge


