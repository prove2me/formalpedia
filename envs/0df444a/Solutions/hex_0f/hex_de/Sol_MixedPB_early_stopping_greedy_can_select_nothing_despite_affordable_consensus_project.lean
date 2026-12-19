-- Prove2me | solution 1 for MixedPB.early_stopping_greedy_can_select_nothing_despite_affordable_consensus_project
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:47:26.973171+00:00
-- url     : https://prove2.me/submissions/48b8e47b-0609-4895-a31f-f6bcaf1b7274

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB
namespace EarlyGreedyEmpty

/-- One voter approving both projects; project 0 costs `2`, project 1 costs `1`, budget `1`. -/
noncomputable def inst : Instance 1 (Fin 2) where
  budget := 1
  approvals := fun _ => Finset.univ
  cost := ![2, 1]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; exact ⟨0, by simp⟩

lemma greedy_mono {B : ℝ} {v : GreedyVariant} {S T : Finset (Fin 2)}
    (h : GreedyRun inst B v S T) : S ⊆ T := by
  induction h with
  | stop => exact le_rfl
  | stop_early => exact le_rfl
  | step_standard S T q _ _ _ ih => exact (Finset.subset_insert q S).trans ih
  | step_early S T q _ _ _ _ ih => exact (Finset.subset_insert q S).trans ih

lemma sup (p : Fin 2) : supporters inst p = Finset.univ := by
  ext i; simp [supporters, inst]

end EarlyGreedyEmpty
end MixedPB

open MixedPB MixedPB.EarlyGreedyEmpty in
theorem solution :
    ∃ (I : Instance 1 (Fin 2)) (y : Fin 2),
      supporters I y = Finset.univ ∧ I.cost y ≤ I.budget ∧
      GreedyRun I I.budget .earlyStopping ∅ ∅ ∧
      (∀ T, GreedyRun I I.budget .standard ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) := by
  refine ⟨inst, 1, sup 1, by simp [inst], ?_, ?_⟩
  · refine GreedyRun.stop_early ∅ 0 rfl ⟨by simp, fun q _ => by rw [sup q, sup 0]⟩ ?_
    simp [costSet, inst]
  · intro T h
    cases h with
    | stop _ hstop =>
      have := hstop 1 (by simp)
      simp [costSet, inst] at this
    | stop_early _ _ hv => cases hv
    | step_standard _ _ p _ _ hrest =>
      intro i
      have hsub := greedy_mono hrest
      exact ⟨p, Finset.mem_inter.mpr ⟨by simp [inst], hsub (by simp)⟩⟩
    | step_early _ _ _ hv => cases hv
