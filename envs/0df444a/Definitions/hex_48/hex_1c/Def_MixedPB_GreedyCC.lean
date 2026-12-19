-- Prove2me | Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
-- name    : MixedPB_GreedyCC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T00:18:16.594743+00:00
-- url     : https://prove2.me/theorems/481c495a-10b7-5a8b-b961-53e1fbfbc54e
-- title:
--   Greedy Chamberlin–Courant (run relation)
-- statement:
--   Greedy Chamberlin–Courant (GreedyCC) for participatory budgeting, adapted to pre-selected projects.
--
--   Let $I$ be a PB instance with budget limit $B$ and let $S$ be the current partial outcome. A voter $i$ is *unrepresented* by $S$ if $A_i \cap S = \emptyset$. The GreedyCC score of a project $p$ is the number of its unrepresented supporters per unit cost:
--   $$
--   \mathrm{score}_S(p) = \frac{|\{ i \in N_p : A_i \cap S = \emptyset \}|}{c(p)} .
--   $$
--
--   Starting from the pre-selected set $P_0$, GreedyCC repeatedly adds an affordable project (one with $p \notin S$ and $c(S) + c(p) \le B$) of maximum score, breaking ties arbitrarily. It stops as soon as no project is affordable or every voter is represented. The relation `GreedyCCRun I B S T` holds when some run started at $S$ ends at $T$, and `IsGreedyCCOutcome I B P₀ P*` says $P^*$ is a possible outcome from $P_0$.
--
--   Like Greedy, GreedyCC needs no adjustment to handle pre-selected projects: it simply selects among the projects outside the current set. It greedily minimizes the number of voters with zero satisfaction and, unlike Greedy and MES, pursues neither efficiency nor proportionality.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Greedy Chamberlin-Courant'

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

noncomputable section

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Greedy-CC score of `p` given the partial outcome `S`: the number of supporters of `p`
that are unrepresented by `S`, per unit cost (Appendix E). -/
def greedyCCScore (I : Instance n P) (S : Finset P) (p : P) : ℝ :=
  ((supporters I p).filter fun i => I.approvals i ∩ S = ∅).card / I.cost p

/-- Run relation of Greedy Chamberlin–Courant with arbitrary tie-breaking (Appendix E):
starting from the pre-selected set, repeatedly add an affordable project maximizing
`greedyCCScore`; stop when no project is affordable or every voter is represented. -/
inductive GreedyCCRun (I : Instance n P) (B : ℝ) : Finset P → Finset P → Prop
  | stop (S : Finset P)
      (hstop : ExhaustiveAt I B S ∨ ∀ i, (I.approvals i ∩ S).Nonempty) :
      GreedyCCRun I B S S
  | step (S T : Finset P) (p : P)
      (hunrep : ∃ i, I.approvals i ∩ S = ∅)
      (haff : AffordableAt I B S p)
      (hmax : ∀ q, AffordableAt I B S q → greedyCCScore I S q ≤ greedyCCScore I S p)
      (hrest : GreedyCCRun I B (insert p S) T) : GreedyCCRun I B S T

def IsGreedyCCOutcome (I : Instance n P) (B : ℝ) (P₀ Pstar : Finset P) : Prop :=
  GreedyCCRun I B P₀ Pstar

end MixedPB


