-- Prove2me | Definitions.hex_15.hex_c3.Def_AnonPricingLarge_profileLaw
-- name    : AnonPricingLarge_profileLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:31:13.445918+00:00
-- url     : https://prove2.me/theorems/15c30ca6-9bcd-59d4-949a-4ccfb727e345
-- title:
--   The product prior $F=\times_{i\in[n]}F_i$
-- statement:
--   The prior over value profiles (Section 2): values are independent, $v_i\sim F_i$, so the profile $v=(v_1,\dots,v_n)$ has the product law $F=\times_{i\in[n]}F_i$ on $\mathbb R^n$. Agents are indexed by $\mathrm{Fin}\,n$; $n=0$ gives the point mass on the empty profile.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 2 (Model), p. 4

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **The product prior `F = ×_{i∈[n]} F_i`.** Jin and Li, *Anonymous Pricing in Large Markets*,
arXiv:2601.16488v1, Section 2 (Model), p. 4: "The private value `v_i` for each agent `i` is drawn independently
from the distribution `F_i`. The prior distribution `F = ×_{i∈[n]} F_i` is publicly known."

`profileLaw F` is the product measure on value profiles `v : Fin n → ℝ`.

**Formalization Note.** Agents are indexed by `Fin n`; `n = 0` (no agent) is allowed and gives the point
mass on the empty profile. -/
noncomputable def profileLaw {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => (F i : Measure ℝ)

end AnonPricingLarge


