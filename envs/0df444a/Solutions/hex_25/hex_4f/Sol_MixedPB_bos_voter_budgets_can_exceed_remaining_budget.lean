-- Prove2me | solution 1 for MixedPB.bos_voter_budgets_can_exceed_remaining_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:15:34.948504+00:00
-- url     : https://prove2.me/submissions/3470cda1-956d-492b-b341-11eb3535400e

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace BOSGapAux

noncomputable def I0 : Instance 2 (Fin 1) where
  budget := 4
  approvals := fun i => if i = 0 then {0} else ∅
  cost := fun _ => 3
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun _ => by norm_num
  support_nonempty := fun p => ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by fin_cases p; simp⟩⟩

lemma supp (p : Fin 1) : supporters I0 p = {0} := by
  ext i
  unfold supporters
  rw [Finset.mem_filter]
  fin_cases p; fin_cases i <;> simp [I0]

lemma cost_eq (p : Fin 1) : I0.cost p = 3 := rfl

end BOSGapAux

open BOSGapAux in
theorem solution :
    ∃ (I : Instance 2 (Fin 1)) (bf : Fin 2 → ℝ) (T : Finset (Fin 1)),
      IsBOSOutcome I I.budget (fun _ => I.budget / 2) ∅ T ∧
      BOSRun I I.budget (fun _ => I.budget / 2) ∅ bf T ∧
      I.budget - costSet I T < ∑ i, bf i ∧
      ∑ _i : Fin 2, I.budget / 2 - ∑ i, bf i < costSet I T - costSet I ∅ := by
  have hb : I0.budget = 4 := rfl
  set bf : Fin 2 → ℝ := bosUpdate I0 (fun _ => I0.budget / 2) 0 1 with hbf
  have hbf0 : bf 0 = 0 := by
    simp only [hbf, bosUpdate, supp, cost_eq, hb, Finset.mem_singleton, if_true]; norm_num
  have hbf1 : bf 1 = 2 := by
    simp only [hbf, bosUpdate, supp, cost_eq, hb, Finset.mem_singleton]; norm_num
  have hcT : costSet I0 {0} = 3 := by simp [costSet, cost_eq]
  have hc0 : costSet I0 ∅ = 0 := by simp [costSet]
  have hstop : BOSRun I0 I0.budget bf {0} bf {0} := by
    refine BOSRun.stop bf {0} (Or.inl ?_)
    intro p hp
    fin_cases p
    simp at hp
  have hrun : BOSRun I0 I0.budget (fun _ => I0.budget / 2) ∅ bf {0} := by
    refine BOSRun.step _ ∅ bf {0} 0 (2/3) 1 ?_ ?_ ?_ ?_
    · refine ⟨Finset.notMem_empty _, ?_⟩
      rw [hc0, cost_eq, hb]; norm_num
    · refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
      rw [supp, Finset.sum_singleton, cost_eq, hb]; norm_num
    · intro q α' ρ' _ hq
      obtain ⟨hα0, hα1, hρ, heq⟩ := hq
      rw [supp, Finset.sum_singleton, cost_eq, hb] at heq
      have h1 : 3 * α' ≤ 2 := by
        have := min_le_left (4 / 2 : ℝ) (α' * ρ' * 3); rw [mul_comm] at heq; linarith
      have h2 : 3 * α' ≤ α' * ρ' * 3 := by
        have := min_le_right (4 / 2 : ℝ) (α' * ρ' * 3); rw [mul_comm] at heq; linarith
      have hρ1 : 1 ≤ ρ' := by nlinarith
      rw [div_le_div_iff₀ (by norm_num) hα0]
      nlinarith
    · simpa using hstop
  refine ⟨I0, bf, {0}, ⟨bf, hrun⟩, hrun, ?_, ?_⟩
  · rw [Fin.sum_univ_two, hbf0, hbf1, hcT, hb]; norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, hbf0, hbf1, hcT, hc0, hb]; norm_num
