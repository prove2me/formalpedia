-- Prove2me | Definitions.hex_7d.hex_47.Def_AnonPricingLarge_SPP
-- name    : AnonPricingLarge_SPP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:53:25.207621+00:00
-- url     : https://prove2.me/theorems/7d47416a-f7f8-504f-8652-c510c3598bcc
-- title:
--   Optimal sequential posted-pricing revenue $\mathrm{SPP}(F)=\max_p\mathrm{SPP}(p,F)$
-- statement:
--   $\mathrm{SPP}(F)=\max_p\mathrm{SPP}(p,F)$ (Section 2), the supremum in $[0,\infty]$ over price vectors with every $p_i\ge0$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 2, p. 5

import Mathlib
import Definitions.hex_8b.hex_e1.Def_AnonPricingLarge_sppRevenue

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Optimal sequential posted-pricing revenue `SPP(F)`.** Jin and Li, *Anonymous Pricing in Large Markets*,
arXiv:2601.16488v1, Section 2, p. 5: "We use `SPP(F) = max_p SPP(p, F)` … to denote the optimal revenue that can
be attained from the family of sequential posted pricing mechanisms".

**Formalization Note.** `max_p` is a supremum in `[0, ∞]` over price vectors with every `p_i ≥ 0`. -/
noncomputable def SPP {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ⨆ (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i), sppRevenue k F p

end AnonPricingLarge


