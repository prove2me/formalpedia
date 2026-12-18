-- Prove2me | Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
-- name    : MixedPB_MixedRule
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:35.366813+00:00
-- url     : https://prove2.me/theorems/2377a32e-e741-524c-b8ae-6c7164eaafb6
-- title:
--   Sequential mixed voting rules
-- statement:
--   Definition 4 as a run relation over a nondecreasing rule-budget schedule, with an explicit predicate locating any constituent stage.
-- source:
--   arXiv:2606.23320v2, Definition 4, PDF p. 4

import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare
import Definitions.hex_b5.hex_ff.Def_MixedPB_VotingRule

set_option autoImplicit false

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

abbrev MixedRule (n : ℕ) (P : Type*) [Fintype P] [DecidableEq P] :=
  List (VotingRule n P)

inductive MixedRun (I : Instance n P) :
    List (VotingRule n P) → List ℝ → Finset P → Finset P → Prop
  | nil (S : Finset P) : MixedRun I [] [] S S
  | cons (R : VotingRule n P) (B : ℝ) (rs : List (VotingRule n P)) (bs : List ℝ)
      (S T U : Finset P) (hstep : T = R I B S)
      (hrest : MixedRun I rs bs T U) : MixedRun I (R :: rs) (B :: bs) S U

def BudgetSchedule (I : Instance n P) (budgets : List ℝ) : Prop :=
  budgets ≠ [] ∧
    (∀ B ∈ budgets, 0 < B ∧ B ≤ I.budget) ∧
    budgets.Pairwise (· ≤ ·)

def IsMixedExecution (I : Instance n P) (rules : List (VotingRule n P))
    (budgets : List ℝ) (P₀ Pstar : Finset P) : Prop :=
  rules.length = budgets.length ∧
  BudgetSchedule I budgets ∧
  (∀ R ∈ rules, IsVotingRule R) ∧
  (∀ B, budgets.head? = some B → costSet I P₀ ≤ B) ∧
  MixedRun I rules budgets P₀ Pstar

/-- A specified constituent stage of a mixed execution, including its actual input and
output.  This encoding permits the MES stage at any position. -/
def HasStage (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (P₀ Pstar : Finset P) (R : VotingRule n P) (B : ℝ)
    (pre post : Finset P) : Prop :=
  ∃ rs₁ rs₂ bs₁ bs₂,
    rules = rs₁ ++ R :: rs₂ ∧ budgets = bs₁ ++ B :: bs₂ ∧
    MixedRun I rs₁ bs₁ P₀ pre ∧ post = R I B pre ∧
    MixedRun I rs₂ bs₂ post Pstar

end MixedPB


