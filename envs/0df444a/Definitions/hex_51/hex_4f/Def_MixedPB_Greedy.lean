-- Prove2me | Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
-- name    : MixedPB_Greedy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:39.297325+00:00
-- url     : https://prove2.me/theorems/514faa91-a058-5bba-9c04-13b94a41a4ff
-- title:
--   Greedy and Greedy with early stopping
-- statement:
--   Run relations for both Greedy variants, retaining every tie-breaking and separately recording tie-breaking in favor of large projects.
-- source:
--   arXiv:2606.23320v2, Greedy rule, PDFs 3-4 and 6

import Definitions.hex_b5.hex_ff.Def_MixedPB_VotingRule

set_option autoImplicit false

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

inductive GreedyVariant
  | standard
  | earlyStopping
  deriving DecidableEq

def MaxSupportUnselected (I : Instance n P) (S : Finset P) (p : P) : Prop :=
  p ∉ S ∧ ∀ q, q ∉ S → (supporters I q).card ≤ (supporters I p).card

/-- `p` has maximum support among the unselected projects that are affordable at `B_G`
(the standard Greedy choice, PDF p. 3: "iteratively selects an affordable project with the
largest number of supporters"). -/
def MaxSupportAffordable (I : Instance n P) (B_G : ℝ) (S : Finset P) (p : P) : Prop :=
  AffordableAt I B_G S p ∧
    ∀ q, AffordableAt I B_G S q → (supporters I q).card ≤ (supporters I p).card

/-- The run relation for Greedy, retaining arbitrary tie-breaking.  The standard variant
selects, at each step, an affordable project of maximum support (skipping unaffordable
projects) and stops only when nothing is affordable.  The early-stopping variant (PDF p. 6)
considers the most supported unselected project and stops as soon as it is unaffordable;
it also stops when no unselected project is affordable (in particular at `S = univ`). -/
inductive GreedyRun (I : Instance n P) (B_G : ℝ) (v : GreedyVariant) :
    Finset P → Finset P → Prop
  | stop (S : Finset P)
      (hstop : ExhaustiveAt I B_G S) : GreedyRun I B_G v S S
  | stop_early (S : Finset P) (p : P)
      (hv : v = .earlyStopping)
      (hmax : MaxSupportUnselected I S p)
      (hunaffordable : B_G < costSet I S + I.cost p) : GreedyRun I B_G v S S
  | step_standard (S T : Finset P) (p : P)
      (hv : v = .standard)
      (hmax : MaxSupportAffordable I B_G S p)
      (hrest : GreedyRun I B_G v (insert p S) T) : GreedyRun I B_G v S T
  | step_early (S T : Finset P) (p : P)
      (hv : v = .earlyStopping)
      (hmax : MaxSupportUnselected I S p)
      (haffordable : costSet I S + I.cost p ≤ B_G)
      (hrest : GreedyRun I B_G v (insert p S) T) : GreedyRun I B_G v S T

def IsGreedyOutcome (I : Instance n P) (v : GreedyVariant) (B_G : ℝ)
    (P₀ Pstar : Finset P) : Prop :=
  GreedyRun I B_G v P₀ Pstar

/-- Tie-breaking in favor of large projects: among the affordable projects tied for
maximum support, the chosen project has maximum cost. -/
def LargeProjectTie (I : Instance n P) (B_G : ℝ) (S : Finset P) (p : P) : Prop :=
  MaxSupportAffordable I B_G S p ∧
    ∀ q, MaxSupportAffordable I B_G S q → I.cost q ≤ I.cost p

inductive LargeTieGreedyRun (I : Instance n P) (B_G : ℝ) :
    Finset P → Finset P → Prop
  | stop (S : Finset P) (hstop : ExhaustiveAt I B_G S) :
      LargeTieGreedyRun I B_G S S
  | step (S T : Finset P) (p : P)
      (hlarge : LargeProjectTie I B_G S p)
      (hrest : LargeTieGreedyRun I B_G (insert p S) T) :
      LargeTieGreedyRun I B_G S T

def IsLargeTieGreedyOutcome (I : Instance n P) (B_G : ℝ)
    (P₀ Pstar : Finset P) : Prop := LargeTieGreedyRun I B_G P₀ Pstar

abbrev Greedy := @IsGreedyOutcome

end MixedPB


