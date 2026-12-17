-- Prove2me | Definitions.hex_8b.hex_e1.Def_AnonPricingLarge_sppRevenue
-- name    : AnonPricingLarge_sppRevenue
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:39:21.286469+00:00
-- url     : https://prove2.me/theorems/8be1850a-23fb-53c4-bc35-906924dad027
-- title:
--   Sequential posted-pricing revenue $\mathrm{SPP}(p,F)$
-- statement:
--   **Sequential posted pricing** (Section 2): personalized prices $p_i$ are offered in decreasing order of $p_i$ until the $k$ units run out; agent $i$ buys, paying $p_i$, iff $v_i\ge p_i$ and a unit remains. Ties among equal prices are broken by index (agent $j$ precedes $i$ when $p_j>p_i$, or $p_j=p_i$ and $j<i$); the revenue does not depend on the tie-break. $\mathrm{SPP}(p,F)$ is the expected total payment, in $[0,\infty]$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 2, p. 5

import Mathlib
import Definitions.hex_15.hex_c3.Def_AnonPricingLarge_profileLaw

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Sequential posted-pricing revenue `SPP(p, F)`.** Jin and Li, *Anonymous Pricing in Large Markets*,
arXiv:2601.16488v1, Section 2, p. 5: "In a sequential posted pricing mechanism, the principal sets a personalized
price `p_i` for each agent `i`. The principal offers `p_i` to agent `i` as a take-or-leave-it offer in decreasing
order of `p_i` until the supply runs out. Let `SPP(p, F)` be the expected revenue from sequential posted pricing
given the price vector `p`."

Agents are approached in decreasing order of price, ties broken by index: agent `j` precedes agent `i` when
`p_j > p_i`, or `p_j = p_i` and `j < i`. Agent `i` buys (and pays `p_i`) iff `v_i ≥ p_i` and fewer than `k` of the
agents preceding `i` bought. `sppRevenue k F p` is the expected total payment.

**Formalization Note.** An agent accepts a price equal to her value. The revenue does not depend on the order
among equal prices (each sale at a tied price earns the same amount and the number of sales is the same), so the
index tie-break is no restriction. Prices enter as `ENNReal.ofReal p_i` (only `p ≥ 0` is used). -/
noncomputable def sppRevenue {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (p : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ∑ i, (if p i ≤ v i ∧
      (Finset.univ.filter fun j => (p i < p j ∨ (p j = p i ∧ j < i)) ∧ p j ≤ v j).card < k
    then ENNReal.ofReal (p i) else 0) ∂(profileLaw F)

end AnonPricingLarge


