-- Prove2me | Definitions.hex_34.hex_7f.Def_DeliberationMatching_SocialChoiceRules
-- name    : DeliberationMatching_SocialChoiceRules
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:14.928673+00:00
-- url     : https://prove2.me/theorems/347f1488-014e-5800-bac9-0a41a80dcb8e
-- title:
--   Social choice rules that use preferences and pairwise deliberation outcomes
-- statement:
--   A **deterministic rule** using individual preferences and the outcomes of pairwise deliberations maps the profile of rankings and the outcome table (the outcome of every pair of voters on every pair of candidates) to a candidate; a **randomized** rule maps the same input to a lottery (a probability mass function on $C$). The rule sees nothing else: neither the metric nor the locations. The expected social cost of a lottery $p$ is $\sum_c p(c)\,SC(c)$.
--
--   **Formalization Note** Giving the rule the outcome of every pair of voters is the richest input of footnote 6 ("equivalent to collecting the joint preferences of all unordered pairs (u, v) of voters"), so a lower bound against these rules holds for every way of forming deliberating pairs. Distortion of a randomized rule is measured by expected social cost, the standard notion the paper's proof of Corollary 4.4 uses.
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Section 4.2, p. 10 (PDF 12), footnote 6

import Mathlib
import Definitions.hex_4d.hex_16.Def_DeliberationMatching_ElectionInstance

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

/-- A **deterministic social choice rule that uses individual preferences and the outcomes of
pairwise deliberations**: its input is the profile of rankings and the outcome table of every
pair of voters on every pair of candidates; its output is a candidate. It sees nothing else
(neither the metric nor the locations).

arXiv:2511.00986v2, Section 4.2, p. 10 (PDF 12), and footnote 6: "this input model is equivalent
to collecting the joint preferences of all unordered pairs (u, v) of voters". -/
abbrev DetRule (V C : Type) : Type := Election V C → (V → V → C → C → Prop) → C

/-- A **randomized** rule with the same input, returning a lottery over the candidates. -/
abbrev RandRule (V C : Type) : Type := Election V C → (V → V → C → C → Prop) → PMF C

/-- The expected social cost `Σ_c p(c) · SC(c)` of a lottery `p`, the numerator of the
distortion of a randomized rule (expected cost over the rule's lottery). -/
noncomputable def lotteryCost {V C : Type} [Fintype V] [Fintype C]
    (D : V ⊕ C → V ⊕ C → ℝ) (p : PMF C) : ℝ :=
  ∑ c, (p c).toReal * socialCost D c

end DeliberationMatching


