-- Prove2me | solution 1 for MixedPB.early_stopping_rescues_large_project_after_budget_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:07:15.955297+00:00
-- url     : https://prove2.me/submissions/e1faff8d-3cae-45bf-98de-410dce09e6b9

import Theorems.hex_ff.hex_42.Thm_MixedPB_mixing_early_stopping_greedy_with_greedy_is_greedy

set_option autoImplicit false

open MixedPB

namespace GRescue

noncomputable def inst : Instance 3 (Fin 2) where
  budget := 10
  approvals := fun i => if i.val < 2 then {0} else {1}
  cost := fun p => if p = 0 then 6 else 5
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by split_ifs <;> norm_num
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩

lemma cost0 : inst.cost 0 = 6 := by simp [inst]
lemma cost1 : inst.cost 1 = 5 := by simp [inst]

lemma supp0 : (supporters inst 0).card = 2 := by
  simp only [supporters, inst]; decide
lemma supp1 : (supporters inst 1).card = 1 := by
  simp only [supporters, inst]; decide

lemma cset_empty : costSet inst ∅ = 0 := by simp [costSet]
lemma cset1 : costSet inst {1} = 5 := by simp [costSet, cost1]
lemma cset0 : costSet inst {0} = 6 := by simp [costSet, cost0]

lemma fin2 (q : Fin 2) : q = 0 ∨ q = 1 := by fin_cases q <;> simp

lemma welfare1 : welfare inst {1} = 5 := by
  simp only [welfare, costSatisfaction, costSet, inst, Fin.sum_univ_three]
  norm_num
lemma welfare0 : welfare inst {0} = 12 := by
  simp only [welfare, costSatisfaction, costSet, inst, Fin.sum_univ_three]
  norm_num

lemma key : ∀ S Q, GreedyRun inst 10 .standard S Q → S = ∅ → Q = {0} := by
  intro S Q h
  induction h with
  | stop S hstop =>
      intro hS; subst hS
      have := hstop 0 (by simp); rw [cset_empty, cost0] at this; norm_num at this
  | stop_early S p hv _ _ => cases hv
  | step_standard S T p _ hmax hrest _ =>
      intro hS; subst hS
      have hp0 : p = 0 := by
        rcases fin2 p with rfl | rfl
        · rfl
        · have := hmax.2 0 ⟨by simp, by rw [cset_empty, cost0]; norm_num⟩
          rw [supp0, supp1] at this; norm_num at this
      subst hp0
      simp only [insert_empty_eq] at hrest
      cases hrest with
      | stop _ _ => rfl
      | stop_early _ _ hv _ _ => cases hv
      | step_standard _ _ q _ hmax' _ =>
          exfalso
          obtain ⟨hq, hc⟩ := hmax'.1
          rcases fin2 q with rfl | rfl
          · simp at hq
          · rw [cset0, cost1] at hc; norm_num at hc
      | step_early _ _ _ hv _ _ _ => cases hv
  | step_early S T p hv _ _ _ _ => cases hv

lemma greedy10 : GreedyRun inst 10 .standard ∅ {0} := by
  have hex : ExhaustiveAt inst 10 {0} := by
    intro q hq
    rcases fin2 q with rfl | rfl
    · simp at hq
    · rw [cset0, cost1]; norm_num
  have hS0 : MaxSupportAffordable inst 10 ∅ 0 := by
    refine ⟨⟨by simp, by rw [cset_empty, cost0]; norm_num⟩, fun q _ => ?_⟩
    rcases fin2 q with rfl | rfl
    · exact le_rfl
    · rw [supp0, supp1]; norm_num
  exact GreedyRun.step_standard ∅ {0} 0 rfl hS0 (by simpa using GreedyRun.stop _ hex)

lemma es5 : GreedyRun inst 5 .earlyStopping ∅ ∅ := by
  refine GreedyRun.stop_early ∅ 0 rfl ⟨by simp, fun q _ => ?_⟩ ?_
  · rcases fin2 q with rfl | rfl
    · exact le_rfl
    · rw [supp0, supp1]; norm_num
  · rw [cset_empty, cost0]; norm_num

end GRescue

open GRescue in
theorem solution : ∃ (I : Instance 3 (Fin 2)), I.budget = 10 ∧
    (∃ T Pstar, IsGreedyOutcome I .standard 5 ∅ T ∧ IsGreedyOutcome I .standard 10 T Pstar ∧
      ∀ Q, IsGreedyOutcome I .standard 10 ∅ Q → welfare I Pstar < welfare I Q) ∧
    (∃ T Q, IsGreedyOutcome I .earlyStopping 5 ∅ T ∧ IsGreedyOutcome I .standard 10 T Q) ∧
    (∀ T Q, IsGreedyOutcome I .earlyStopping 5 ∅ T → IsGreedyOutcome I .standard 10 T Q →
      IsGreedyOutcome I .standard 10 ∅ Q ∧
        ∀ Q', IsGreedyOutcome I .standard 10 ∅ Q' → welfare I Q = welfare I Q') := by
  have hS1 : MaxSupportAffordable inst 5 ∅ 1 := by
    refine ⟨⟨by simp, by rw [cset_empty, cost1]; norm_num⟩, fun q hq => ?_⟩
    rcases fin2 q with rfl | rfl
    · have := hq.2; rw [cset_empty, cost0] at this; norm_num at this
    · exact le_rfl
  have hex5 : ExhaustiveAt inst 5 {1} := by
    intro q hq
    rcases fin2 q with rfl | rfl
    · rw [cset1, cost0]; norm_num
    · simp at hq
  have hex10 : ExhaustiveAt inst 10 {1} := by
    intro q hq
    rcases fin2 q with rfl | rfl
    · rw [cset1, cost0]; norm_num
    · simp at hq
  refine ⟨inst, rfl, ⟨{1}, {1}, ?_, GreedyRun.stop _ hex10, ?_⟩, ⟨∅, {0}, es5, greedy10⟩, ?_⟩
  · exact GreedyRun.step_standard ∅ {1} 1 rfl hS1 (by simpa using GreedyRun.stop _ hex5)
  · intro Q hQ
    rw [key ∅ Q hQ rfl, welfare0, welfare1]; norm_num
  · intro T Q hT hQ
    have hstd : IsGreedyOutcome inst .standard 10 ∅ Q :=
      (mixing_early_stopping_greedy_with_greedy_is_greedy inst 5 10 (by norm_num) ∅ Q).mpr ⟨T, hT, hQ⟩
    refine ⟨hstd, fun Q' hQ' => ?_⟩
    rw [key ∅ Q hstd rfl, key ∅ Q' hQ' rfl]
