-- Prove2me | solution 1 for MixedPB.early_stopping_equal_split_ejr1_at_min_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:08:35.829748+00:00
-- url     : https://prove2.me/submissions/5d11bfcf-75bd-45fe-b619-42a0a1ecf0d2

import Theorems.hex_15.hex_43.Thm_MixedPB_theorem_3_early_stopping_strong_ejr_plus
import Theorems.hex_bc.hex_66.Thm_MixedPB_strongEJRPlus_cost_implies_ejrPlus
import Theorems.hex_2a.hex_68.Thm_MixedPB_ejr_plus_implies_ejr1
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (GreedyR MESR : VotingRule n P)
    (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
    (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ)
    (hmix : IsMixedExecution I (GreedyR :: MESR :: later)
      (B_G :: B_MES :: laterBudgets) ∅ final)
    (hgreedyRule : GreedyR I B_G ∅ = pre)
    (hgreedy : IsGreedyOutcome I .earlyStopping B_G ∅ pre)
    (hmesRule : MESR I B_MES pre = mesOut)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre
      ((B_MES - costSet I pre) / I.budget) π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJR1 I αE final :=
  ejr_plus_implies_ejr1 I αE final
    (strongEJRPlus_cost_implies_ejrPlus I αE final
      (theorem_3_early_stopping_strong_ejr_plus I GreedyR MESR later B_G B_MES laterBudgets
        pre mesOut final π b αE hmix hgreedyRule hgreedy hmesRule hequal hprofile hmin hmes))
