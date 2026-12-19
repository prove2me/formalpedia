-- Prove2me | Definitions.hex_50.hex_cb.Def_PosNegVotes_PAV
-- name    : PosNegVotes_PAV
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:27.626078+00:00
-- url     : https://prove2.me/theorems/50cbfaef-4f98-5365-bd9a-49fa8974ec23
-- title:
--   PAV for positive and negative votes
-- statement:
--   The **PAV score** of a committee $W$ is $\sum_{i \in V} H(u_i(W))$, where $H(x) = \sum_{j=1}^{x} 1/j$ and $u_i(W) = |P(W) \cap (A_i \cup \neg D_i)|$. A committee $W$ with $|W| \le k$ is **an outcome of PAV** if it maximises the PAV score among all committees of size at most $k$; every maximiser is an outcome.
--
--   **Formalization Note** The paper maximises over feasible outcomes of $C \cup \neg C$. Adding $\neg c$ for an undecided $c$ never lowers the score, so the maximisers are complete outcomes $P(W)$ of committees, with the same utilities.
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, §3.2, PDF p. 8

import Mathlib
import Definitions.hex_04.hex_03.Def_PosNegVotes_SymmetricUtility

namespace PosNegVotes

namespace Election

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
variable (E : Election V C)

/-- The PAV score `∑_{i ∈ V} f(|W ∩ (A_i ∪ ¬D_i)|)` with `f(x) = ∑_{j=1}^x 1/j` (§3.2, PDF p. 8),
of the complete outcome `P(W)` of a committee `W`. `harmonic x = ∑_{j=1}^x 1/j`. -/
noncomputable def pavScore (W : Finset C) : ℝ := ∑ i, (harmonic (E.utility i W) : ℝ)

/-- `W` is **an outcome of PAV for positive and negative votes** (§3.2, PDF p. 8): a feasible
outcome maximising `∑_{i ∈ V} H(|W ∩ (A_i ∪ ¬D_i)|)`.

**Formalization Note** Outcomes are complete outcomes `P(W)` of committees `W ⊆ C`, `|W| ⩽ k`.
Completing a feasible outcome (adding `¬c` for every undecided `c`) never lowers the score and
leaves it unchanged only if no voter disapproves such a `c` (PDF p. 6, p. 9), so the maximising
committees and their utilities are the same. Every maximiser is an outcome (no tie-breaking). -/
def IsPAVOutcome (W : Finset C) : Prop :=
  W.card ≤ E.k ∧ ∀ W' : Finset C, W'.card ≤ E.k → E.pavScore W' ≤ E.pavScore W

end Election

end PosNegVotes


