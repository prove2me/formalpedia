-- Prove2me | Definitions.hex_21.hex_74.Def_AnonPricingLarge_apRevenue
-- name    : AnonPricingLarge_apRevenue
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:39:12.230401+00:00
-- url     : https://prove2.me/theorems/21749257-5221-598f-b553-423bf25f3125
-- title:
--   Anonymous-pricing revenue $\mathrm{AP}(p,F)$
-- statement:
--   **Anonymous pricing** (Section 2): the price $p$ is offered to every agent, in an arbitrary order, until the $k$ units run out. Whatever the order, exactly $\min(k,\#\{i:v_i\ge p\})$ units are sold at $p$, so
--   $$\mathrm{AP}(p,F)=p\cdot\mathbb E_{v\sim F}\big[\min(k,\#\{i:v_i\ge p\})\big].$$
--   An agent accepts a price equal to her value. The value lies in $[0,\infty]$ (only $p\ge0$ is used).
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 2, p. 5

import Mathlib
import Definitions.hex_15.hex_c3.Def_AnonPricingLarge_profileLaw

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Anonymous-pricing revenue `AP(p, F)`.** Jin and Li, *Anonymous Pricing in Large Markets*,
arXiv:2601.16488v1, Section 2, p. 5: "In an anonymous pricing mechanism, the principal sets an anonymous price
`p` for all agents. The principal offers `p` to each agent `i` as a take-or-leave-it offer in an arbitrary order
until the supply runs out. Let `AP(p, F)` be the expected revenue from anonymous pricing given the anonymous
price `p`."

`apRevenue k F p = p · E_{v∼F}[min(k, #{i : v_i ≥ p})]`: whatever the order, exactly
`min(k, #accepting agents)` units are sold at price `p`.

**Formalization Note.** An agent accepts a take-it-or-leave-it price equal to her value (`v_i ≥ p`). The
revenue is a value in `[0, ∞]`, with the price entering as `ENNReal.ofReal p` (only `p ≥ 0` is used). -/
noncomputable def apRevenue {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal p *
    ∫⁻ v, ((min k (Finset.univ.filter fun i => p ≤ v i).card : ℕ) : ℝ≥0∞) ∂(profileLaw F)

end AnonPricingLarge


