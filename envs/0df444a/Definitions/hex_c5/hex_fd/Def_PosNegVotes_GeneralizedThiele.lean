-- Prove2me | Definitions.hex_c5.hex_fd.Def_PosNegVotes_GeneralizedThiele
-- name    : PosNegVotes_GeneralizedThiele
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:06.763175+00:00
-- url     : https://prove2.me/theorems/c5fd0cd7-5e5e-57a8-b8c9-88ec8c7ca63c
-- title:
--   Generalized Thiele rules
-- statement:
--   For a scoring function $f : \mathbb N^2 \to \mathbb R$, the **generalized Thiele rule induced by $f$** selects, for each election, a committee $W \subseteq C$ with $|W| \le k$ maximising $\sum_{i \in V} f(|W \cap A_i|, |W \cap D_i|)$ (ties broken arbitrarily).
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, §4.3, PDF p. 17

import Mathlib
import Definitions.hex_c6.hex_9f.Def_PosNegVotes_Election

namespace PosNegVotes

namespace Election

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
variable (E : Election V C)

/-- The score `∑_{i ∈ V} f(|W ∩ A_i|, |W ∩ D_i|)` of a committee `W` under the scoring function
`f : ℕ² → ℝ` (generalized Thiele rules, §4.3, PDF p. 17). -/
noncomputable def genThieleScore (f : ℕ → ℕ → ℝ) (W : Finset C) : ℝ :=
  ∑ i, f (W ∩ E.A i).card (W ∩ E.D i).card

/-- `W` is selected by the **generalized Thiele rule induced by `f`** (§4.3, PDF p. 17): a
feasible outcome of the asymmetric model (`W ⊆ C`, `|W| ⩽ k`) maximising `genThieleScore f`
(any maximiser; the rule's tie-breaking is arbitrary).

**Formalization Note** `f : ℕ² → ℝ` is curried, `f z s`. -/
def IsGenThieleOutcome (f : ℕ → ℕ → ℝ) (W : Finset C) : Prop :=
  W.card ≤ E.k ∧ ∀ W' : Finset C, W'.card ≤ E.k → E.genThieleScore f W' ≤ E.genThieleScore f W

end Election

end PosNegVotes


