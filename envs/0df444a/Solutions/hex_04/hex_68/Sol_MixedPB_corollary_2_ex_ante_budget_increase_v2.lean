-- Prove2me | solution 1 for MixedPB.corollary_2_ex_ante_budget_increase_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:57:49.387634+00:00
-- url     : https://prove2.me/submissions/5129f64f-0f3f-40c6-b8df-4339957889a4

import Theorems.hex_0f.hex_46.Thm_MixedPB_corollary_2_ex_ante_share_bounds
import Theorems.hex_5b.hex_e6.Thm_MixedPB_corollary_2_null_and_value_based_parts
import Theorems.hex_51.hex_c0.Thm_MixedPB_theorem_3_greedy_equal_split_ejr_plus_two_v2
import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB

theorem solution :
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (P₀ : Finset P) (B_MES α β αPlus : ℝ) (x : ℕ)
      (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I P₀ + α * I.budget →
      IsExAnteIncrease I P₀ α β x π b →
      IsMinimumVoterBudgetShare I π b αPlus →
      IncreasedShare I α β x ≤ αPlus ∧
        αPlus ≤ (B_MES + (x : ℝ) * β) / I.budget) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P) (B_MES α β αPlus : ℝ) (x : ℕ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R (B_MES + (x : ℝ) * β) pre mesOut →
      IsExAnteIncrease I pre α β x π b → IsNullPayment π →
      IsMinimumVoterBudgetShare I π b αPlus → IsCostMESOutcome I pre b mesOut →
      EJRPlus I αPlus final) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P)
      (B_MES α β αPlus vstar : ℝ) (x : ℕ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R (B_MES + (x : ℝ) * β) pre mesOut →
      IsExAnteIncrease I pre α β x π b →
      IsValueBasedPayment I I.cost (B_MES + (x : ℝ) * β) pre π vstar →
      IsMinimumVoterBudgetShare I π b αPlus → IncreasedShare I α β x ≤ αPlus →
      IsCostMESOutcome I pre b mesOut →
      EJRPlus I αPlus final) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (GreedyR MESR : VotingRule n P)
      (later : List (VotingRule n P)) (B_G B_MES α β αPlus : ℝ) (x : ℕ)
      (laterBudgets : List ℝ) (pre mesOut final : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I (GreedyR :: MESR :: later)
        (B_G :: (B_MES + (x : ℝ) * β) :: laterBudgets) ∅ final →
      GreedyR I B_G ∅ = pre → IsGreedyOutcome I .earlyStopping B_G ∅ pre →
      MESR I (B_MES + (x : ℝ) * β) pre = mesOut →
      IsExAnteIncrease I pre α β x π b → IsEqualSplitPayment I pre π →
      IsMinimumVoterBudgetShare I π b αPlus → IsCostMESOutcome I pre b mesOut →
      EJRPlusK I αPlus 2 final) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left
  · intro n P _ _ I rules budgets initial final R B_MES α β αPlus x pre mesOut π b
    exact corollary_2_null_and_value_based_parts.{_, 0}.1 I rules budgets initial final R B_MES α β αPlus x pre mesOut π b
  · intro n P _ _ I rules budgets initial final R B_MES α β αPlus vstar x pre mesOut π b
    exact corollary_2_null_and_value_based_parts.{0, _}.2 I rules budgets initial final R B_MES α β αPlus vstar x pre mesOut π b
  rotate_left
  · intro n P _ _ I P₀ B_MES α β αPlus x π b _ hB h hα
    exact corollary_2_ex_ante_share_bounds I P₀ B_MES α β αPlus x π b hB h hα
  · intro n P _ _ I GreedyR MESR later B_G B_MES α β αPlus x laterBudgets pre mesOut final π b
      _ hB hmix hgr hg hmr hinc heq hmin hmes
    have hshare : IncreasedShare I α β x = ((B_MES + (x : ℝ) * β) - costSet I pre) / I.budget := by
      unfold IncreasedShare
      rw [hB]
      field_simp [I.budget_pos.ne']
      ring
    have hprof : IsPreallocationProfile I pre (((B_MES + (x : ℝ) * β) - costSet I pre) / I.budget) π b := by
      rw [← hshare]; exact hinc
    exact theorem_3_greedy_equal_split_ejr_plus_two_v2 I GreedyR MESR later B_G (B_MES + (x : ℝ) * β)
      laterBudgets pre mesOut final π b αPlus hmix hgr hg hmr heq hprof hmin hmes
