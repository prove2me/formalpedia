-- Prove2me | Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal
-- name    : MixedPB_SeqPhragmenOriginal
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T04:19:19.171429+00:00
-- url     : https://prove2.me/theorems/5e0aba19-7f91-5617-b06c-16cabde395a3
-- title:
--   Original Sequential Phragmén (load formulation)
-- statement:
--   The original Sequential Phragmén rule for approval-based participatory budgeting, in its load formulation.
--
--   Every voter $i$ has a load $\ell_i$. At time $t$, the supporters $N_p$ of a project $p$ have jointly earned
--
--   $$
--   \sum_{i\in N_p}(t-\ell_i)
--   $$
--
--   towards $p$. Each step finds the minimum time $t$ at which some affordable project $p$ (one that is not yet selected and fits the remaining budget $B$) satisfies $\sum_{i\in N_p}(t-\ell_i)=c(p)$. It selects $p$ and sets the load of every supporter of $p$ to $t$. The rule stops when the outcome is exhaustive or no affordable project has a supporter. Ties are broken arbitrarily, so the run is a relation `SeqPhragmenOrigRun I B ℓ S ℓf T` from a start state (loads $\ell$, selected set $S$) to a final state (loads $\ell^f$, outcome $T$).
--
--   The rule's earned amount is not truncated at $0$. The paper's adaptation to pre-selected projects (`SeqPhragmenRun`) replaces $t-\ell_i$ by $\max(0,t-\ell_i)$ and the new load $t$ by $\max(\ell_i,t)$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmen paragraph, original affordability condition sum_{i in N_p} b_i - l_i = c(p)); Brill, Freeman, Janson, Lackner (2024); Los, Christoff, Grossi (2022)

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

noncomputable section

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Original Sequential Phragmén affordability (Appendix E): at time `t` the supporters of `p`
have collectively earned `∑_{i∈N_p} (t - ℓ_i)` (no truncation at `0`). -/
def phragmenEarnedOrig (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) : ℝ :=
  ∑ i ∈ supporters I p, (t - ℓ i)

/-- Original load update: all supporters of the bought project `p` get load `t`. -/
def phragmenUpdateOrig (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) : Fin n → ℝ :=
  fun i => if i ∈ supporters I p then t else ℓ i

/-- Run relation of the original Sequential Phragmén rule with arbitrary tie-breaking
(Appendix E): each step buys an affordable project `p` at the minimum time `t` at which
`∑_{i∈N_p} (t - ℓ_i) = c(p)` for some affordable project; the rule stops when the outcome is
exhaustive or no affordable project is supported by any voter. -/
inductive SeqPhragmenOrigRun (I : Instance n P) (B : ℝ) :
    (Fin n → ℝ) → Finset P → (Fin n → ℝ) → Finset P → Prop
  | stop (ℓ : Fin n → ℝ) (S : Finset P)
      (hstop : ExhaustiveAt I B S ∨ ∀ q, AffordableAt I B S q → supporters I q = ∅) :
      SeqPhragmenOrigRun I B ℓ S ℓ S
  | step (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P) (p : P) (t : ℝ)
      (haff : AffordableAt I B S p)
      (ht : phragmenEarnedOrig I ℓ p t = I.cost p)
      (hmin : ∀ q, AffordableAt I B S q → ∀ s < t, phragmenEarnedOrig I ℓ q s < I.cost q)
      (hrest : SeqPhragmenOrigRun I B (phragmenUpdateOrig I ℓ p t) (insert p S) ℓf T) :
      SeqPhragmenOrigRun I B ℓ S ℓf T

end MixedPB


