-- Prove2me | solution 1 for MixedPB.theorem_3_early_stopping_strong_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:06:59.171526+00:00
-- url     : https://prove2.me/submissions/80180d61-0dbf-4cbb-ab9d-9f0ddaf82047

import Theorems.hex_ef.hex_2b.Thm_MixedPB_theorem_5_without_share_hypothesis
import Theorems.hex_bf.hex_eb.Thm_MixedPB_threshold_value_exists
import Theorems.hex_c5.hex_87.Thm_MixedPB_equal_split_eq_value_based_of_greedy_early_stopping
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB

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
    StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ αE final := by
  obtain ⟨vstar, hv⟩ := threshold_value_exists I I.cost B_MES pre
  have hvb : IsValueBasedPayment I I.cost B_MES pre π vstar := by
    refine ⟨I.cost_pos, hv, ?_⟩
    rw [equal_split_eq_value_based_of_greedy_early_stopping I B_G B_MES pre hgreedy vstar hv]
    exact hequal
  have hrun := hmix.2.2.2.2
  have hstage : HasStage I (GreedyR :: MESR :: later) (B_G :: B_MES :: laterBudgets) ∅ final
      MESR B_MES pre mesOut := by
    cases hrun with
    | cons _ _ _ _ _ T _ hT hrest =>
      cases hrest with
      | cons _ _ _ _ _ U _ hU hrest2 =>
        refine ⟨[GreedyR], later, [B_G], laterBudgets, rfl, rfl, ?_, ?_, ?_⟩
        · exact MixedRun.cons GreedyR B_G [] [] ∅ pre pre hgreedyRule.symm (MixedRun.nil pre)
        · exact hmesRule.symm
        · have hT' : T = pre := hT.trans hgreedyRule
          subst hT'
          have hU' : U = mesOut := hU.trans hmesRule
          subst hU'
          exact hrest2
  exact theorem_5_without_share_hypothesis I ⟨I.cost, I.cost_pos⟩ _ _ ∅ final MESR B_MES _ αE
    vstar pre mesOut π b hmix hstage rfl hprofile hvb hmin hmes
