-- Prove2me | Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
-- name    : MixedPB_SeqPhragmen
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T01:01:10.778589+00:00
-- url     : https://prove2.me/theorems/c9f7f970-47a6-54fd-8a96-13385d8ca219
-- title:
--   Adapted Sequential Phragmén (mixed-rules framework)
-- statement:
--   The adapted **Sequential Phragmén** rule for the mixed-rules framework (Appendix E).
--
--   Voters $i\in N$ carry loads $\ell_i$. Initially these are the payments $\pi_i$ that a pre-allocation method assigns for the pre-selected projects $P_0$; without pre-selection they are all $0$.
--
--   **Earned money.** At time $t$, the supporters $N_p$ of a project $p$ have collectively earned
--
--   $$
--   E_\ell(p,t)=\sum_{i\in N_p}\max(0,\,t-\ell_i).
--   $$
--
--   A voter whose load already exceeds $t$, for instance because they paid for pre-selected projects, contributes nothing.
--
--   **Step.** Given the current loads $\ell$ and selected set $S$, the rule picks a project $p\notin S$ with $c(S)+c(p)\le B$ and a time $t$ such that:
--
--   1. $E_\ell(p,t)=c(p)$;
--   2. no affordable project is fully earned earlier: for every affordable $q$ and every $s<t$, $E_\ell(q,s)<c(q)$.
--
--   It then adds $p$ and updates the loads to
--
--   $$
--   \ell'_i=\begin{cases}\max(\ell_i,t) & i\in N_p,\\ \ell_i & \text{otherwise.}\end{cases}
--   $$
--
--   Ties are broken arbitrarily.
--
--   **Stop.** The rule stops when the outcome is exhaustive (no unselected project fits the budget), or when no affordable project is supported by any voter.
--
--   The Lean relation `SeqPhragmenRun I B ℓ S ℓf T` states that, starting from loads $\ell$ and selected set $S$, some run ends with loads $\ell_f$ and outcome $T$. `IsSeqPhragmenOutcome I B π P₀ P*` states that $P^*$ is reachable from the initial loads $\pi$ and the pre-selected set $P_0$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Sequential Phragmén'

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

noncomputable section

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Adapted Sequential Phragmén affordability (Appendix E): at time `t`, the supporters of `p`
whose load is below `t` have collectively earned `∑_{i∈N_p} max(0, t - ℓ_i)`. -/
def phragmenEarned (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) : ℝ :=
  ∑ i ∈ supporters I p, max 0 (t - ℓ i)

/-- Load update after buying `p` at time `t`: paying supporters' loads become `t`
(voters already loaded beyond `t` pay nothing and keep their load). -/
def phragmenUpdate (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) : Fin n → ℝ :=
  fun i => if i ∈ supporters I p then max (ℓ i) t else ℓ i

/-- Run relation of the adapted Sequential Phragmén rule with arbitrary tie-breaking
(Appendix E). `SeqPhragmenRun I B ℓ S ℓf T`: starting from loads `ℓ` and selected set `S`,
the rule can end with loads `ℓf` and outcome `T`. Each step buys an affordable project `p`
at the minimum time `t` at which some affordable project is fully earned; the rule stops when
the outcome is exhaustive or no affordable project is supported by any voter. -/
inductive SeqPhragmenRun (I : Instance n P) (B : ℝ) :
    (Fin n → ℝ) → Finset P → (Fin n → ℝ) → Finset P → Prop
  | stop (ℓ : Fin n → ℝ) (S : Finset P)
      (hstop : ExhaustiveAt I B S ∨ ∀ q, AffordableAt I B S q → supporters I q = ∅) :
      SeqPhragmenRun I B ℓ S ℓ S
  | step (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P) (p : P) (t : ℝ)
      (haff : AffordableAt I B S p)
      (ht : phragmenEarned I ℓ p t = I.cost p)
      (hmin : ∀ q, AffordableAt I B S q → ∀ s < t, phragmenEarned I ℓ q s < I.cost q)
      (hrest : SeqPhragmenRun I B (phragmenUpdate I ℓ p t) (insert p S) ℓf T) :
      SeqPhragmenRun I B ℓ S ℓf T

/-- `Pstar` is an outcome of adapted Sequential Phragmén with budget `B`, pre-selected
projects `P₀`, and initial loads `π` (the stage-(1) payments of a pre-allocation method). -/
def IsSeqPhragmenOutcome (I : Instance n P) (B : ℝ) (π : Fin n → ℝ) (P₀ Pstar : Finset P) :
    Prop :=
  ∃ ℓf, SeqPhragmenRun I B π P₀ ℓf Pstar

end MixedPB


