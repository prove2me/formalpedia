-- Prove2me | solution 1 for MixedPB.early_stopping_greedy_can_leave_budget_unspent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:16:23.622644+00:00
-- url     : https://prove2.me/submissions/79381fdc-f2e1-47bd-b930-ee68c16099c8

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace ESUn

/-- Two voters approve project `0` (cost 2), one voter approves project `1` (cost 1). -/
noncomputable def inst : Instance 3 (Fin 2) where
  budget := 1
  approvals := fun i => if i.val < 2 then {0} else {1}
  cost := fun p => if p = 0 then 2 else 1
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by split_ifs <;> norm_num
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩

lemma cost0 : inst.cost 0 = 2 := by simp [inst]
lemma cost1 : inst.cost 1 = 1 := by simp [inst]
lemma supp0 : (supporters inst 0).card = 2 := by simp only [supporters, inst]; decide
lemma supp1 : (supporters inst 1).card = 1 := by simp only [supporters, inst]; decide
lemma cset_empty : costSet inst ∅ = 0 := by simp [costSet]
lemma cset1 : costSet inst {1} = 1 := by simp [costSet, cost1]
lemma fin2 (q : Fin 2) : q = 0 ∨ q = 1 := by fin_cases q <;> simp

end ESUn

open ESUn in
theorem solution : ∃ (n : ℕ) (I : Instance n (Fin 2)) (S : Finset (Fin 2)),
    (∀ E, IsGreedyOutcome I .earlyStopping I.budget ∅ E → E = ∅) ∧
    IsGreedyOutcome I .standard I.budget ∅ S ∧ costSet I S = I.budget := by
  have hb : inst.budget = 1 := rfl
  refine ⟨3, inst, {1}, ?_, ?_, by rw [cset1, hb]⟩
  · intro E hE
    rw [hb] at hE
    unfold IsGreedyOutcome at hE
    cases hE with
    | stop _ hstop =>
        rfl
    | stop_early _ _ _ _ _ => rfl
    | step_standard _ _ _ hv _ _ => cases hv
    | step_early _ _ p _ hmax haff _ =>
        exfalso
        rcases fin2 p with rfl | rfl
        · rw [cset_empty, cost0] at haff; norm_num at haff
        · have := hmax.2 0 (by simp)
          rw [supp0, supp1] at this; norm_num at this
  · rw [hb]
    have hS1 : MaxSupportAffordable inst 1 ∅ 1 := by
      refine ⟨⟨by simp, by rw [cset_empty, cost1]; norm_num⟩, fun q hq => ?_⟩
      rcases fin2 q with rfl | rfl
      · have := hq.2; rw [cset_empty, cost0] at this; norm_num at this
      · exact le_rfl
    have hex : ExhaustiveAt inst 1 {1} := by
      intro q hq
      rcases fin2 q with rfl | rfl
      · rw [cset1, cost0]; norm_num
      · simp at hq
    exact GreedyRun.step_standard ∅ {1} 1 rfl hS1 (by simpa using GreedyRun.stop _ hex)
