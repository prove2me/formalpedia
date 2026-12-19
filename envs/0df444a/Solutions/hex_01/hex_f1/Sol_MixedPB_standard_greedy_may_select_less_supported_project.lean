-- Prove2me | solution 1 for MixedPB.standard_greedy_may_select_less_supported_project
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:57:05.517298+00:00
-- url     : https://prove2.me/submissions/7fdb7c3f-e8f1-4d33-9326-5159a1f47a6c

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace GSplitS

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

end GSplitS

open GSplitS in
theorem solution : ∃ (n : ℕ) (I : Instance n (Fin 2)) (B : ℝ) (E : Finset (Fin 2)) (p q : Fin 2),
    IsGreedyOutcome I .standard B ∅ E ∧ p ∈ E ∧ q ∉ E ∧
      (supporters I p).card < (supporters I q).card := by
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
  refine ⟨3, inst, 5, {1}, 1, 0, ?_, by simp, by simp, by rw [supp0, supp1]; norm_num⟩
  exact GreedyRun.step_standard ∅ {1} 1 rfl hS1 (by simpa using GreedyRun.stop _ hex5)
