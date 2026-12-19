-- Prove2me | Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
-- name    : MixedPB_ValueGreedy
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T00:29:58.409326+00:00
-- url     : https://prove2.me/theorems/8cd6271b-85d3-593a-9fb7-e62ce351b851
-- title:
--   Value-for-money Greedy (general satisfaction)
-- statement:
--   Greedy for general satisfaction functions (value-for-money Greedy), adapted to pre-selected projects.
--
--   Let $I$ be a PB instance and $\mu$ an additive satisfaction function in which every supporter of a project $p$ derives the same satisfaction $\mu(p)$. The *value for money* of $p$ is
--   $$
--   v(p) = \frac{|N_p| \, \mu(p)}{c(p)} .
--   $$
--   Starting from a pre-selected set $P_0$ with budget limit $B$, value-for-money Greedy repeatedly adds an affordable project ($p \notin S$ with $c(S) + c(p) \le B$) of maximum value for money, breaking ties arbitrarily, and stops when no project is affordable. `ValueGreedyRun I μ B S T` holds when some run from $S$ ends at $T$, and `IsValueGreedyOutcome I μ B P₀ P*` says that $P^*$ is a possible outcome from $P_0$.
--
--   This is the extension of Greedy described in Section 7.2 of the paper: "Greedy sequentially selecting the affordable project with highest value for money". Under cost satisfaction ($\mu = c$) it is the standard Greedy rule, because then $v(p) = |N_p|$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 'General Satisfaction Functions' (Greedy selects the affordable project with highest value for money)

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

noncomputable section

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Greedy for a general (additive, shared) satisfaction function `μ` (Section 7.2): starting
from the pre-selected set, repeatedly add an affordable project of maximum value for money
`v(p) = |N_p| μ(p) / c(p)` (ties broken arbitrarily), until no project is affordable. -/
inductive ValueGreedyRun (I : Instance n P) (μ : P → ℝ) (B : ℝ) : Finset P → Finset P → Prop
  | stop (S : Finset P) (hstop : ExhaustiveAt I B S) : ValueGreedyRun I μ B S S
  | step (S T : Finset P) (p : P)
      (haff : AffordableAt I B S p)
      (hmax : ∀ q, AffordableAt I B S q → projectValue I μ q ≤ projectValue I μ p)
      (hrest : ValueGreedyRun I μ B (insert p S) T) : ValueGreedyRun I μ B S T

def IsValueGreedyOutcome (I : Instance n P) (μ : P → ℝ) (B : ℝ) (P₀ Pstar : Finset P) : Prop :=
  ValueGreedyRun I μ B P₀ Pstar

end MixedPB


