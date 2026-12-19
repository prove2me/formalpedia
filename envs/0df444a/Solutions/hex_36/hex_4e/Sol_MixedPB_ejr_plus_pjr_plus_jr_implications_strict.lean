-- Prove2me | solution 1 for MixedPB.ejr_plus_pjr_plus_jr_implications_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:15:48.530324+00:00
-- url     : https://prove2.me/submissions/16b7193d-4bf3-44b7-859b-5c491ba25df2

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

namespace MixedPB
namespace HierStrict

/-- Instance A: voters 0,1; projects 0 (voter 0, cost 1), 1 (voter 1, cost 1),
2 (both voters, cost 1/2). Outcome {0,1}. -/
def apprA : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 2} else {1, 2}
noncomputable def cstA : Fin 3 → ℝ := fun p => if p = 2 then 1 / 2 else 1

noncomputable def IA : Instance 2 (Fin 3) where
  budget := 2
  approvals := apprA
  cost := cstA
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; unfold cstA; split_ifs <;> norm_num
  support_nonempty := by
    intro p; fin_cases p
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩

/-- Instance B: voters 0,1 both approve projects 0 (cost 1/2) and 1 (cost 1). Outcome {0}. -/
noncomputable def cstB : Fin 2 → ℝ := fun p => if p = 0 then 1 / 2 else 1

noncomputable def IB : Instance 2 (Fin 2) where
  budget := 2
  approvals := fun _ => Finset.univ
  cost := cstB
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; unfold cstB; split_ifs <;> norm_num
  support_nonempty := by intro p; exact ⟨0, by simp⟩

lemma groups (N' : Finset (Fin 2)) (h : N'.Nonempty) :
    N' = {0} ∨ N' = {1} ∨ N' = {0, 1} := by
  revert N'; decide

end HierStrict
end MixedPB

open MixedPB MixedPB.HierStrict in
theorem solution :
    (∃ (I : Instance 2 (Fin 3)) (Q : Finset (Fin 3)),
      (∀ N' : Finset (Fin 2), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
        1 * (N'.card : ℝ) * I.budget / (2 : ℕ)
          < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p) ∧
      ¬ EJRPlus I 1 Q) ∧
    (∃ (I : Instance 2 (Fin 2)) (Q : Finset (Fin 2)),
      (∀ N' : Finset (Fin 2), N'.Nonempty → (∀ i ∈ N', I.approvals i ∩ Q = ∅) →
        ∀ p ∈ commonApproved I N' \ Q, 1 * (N'.card : ℝ) * I.budget / (2 : ℕ) < I.cost p) ∧
      ¬ (∀ N' : Finset (Fin 2), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
        1 * (N'.card : ℝ) * I.budget / (2 : ℕ)
          < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p)) := by
  refine ⟨⟨IA, {0, 1}, ?_, ?_⟩, ⟨IB, {0}, ?_, ?_⟩⟩
  · intro N' hN p hp
    have hp2 : p = 2 := by
      have : p ∉ ({0, 1} : Finset (Fin 3)) := (Finset.mem_sdiff.1 hp).2
      fin_cases p <;> simp_all
    subst hp2
    rcases groups N' hN with rfl | rfl | rfl
    · have hf : (({0, 1} : Finset (Fin 3)).filter fun q => ∃ i ∈ ({0} : Finset (Fin 2)),
          q ∈ IA.approvals i) = {0} := by decide
      rw [hf]; simp [costSet, IA, cstA]
    · have hf : (({0, 1} : Finset (Fin 3)).filter fun q => ∃ i ∈ ({1} : Finset (Fin 2)),
          q ∈ IA.approvals i) = {1} := by decide
      rw [hf]; simp [costSet, IA, cstA]
    · have hf : (({0, 1} : Finset (Fin 3)).filter fun q => ∃ i ∈ ({0, 1} : Finset (Fin 2)),
          q ∈ IA.approvals i) = {0, 1} := by decide
      rw [hf, costSet, Finset.sum_pair (by decide)]
      simp [IA, cstA]; norm_num
  · intro h
    have hp : (2 : Fin 3) ∈ commonApproved IA {0, 1} \ {0, 1} := by decide
    obtain ⟨i, hi, hlt⟩ := h {0, 1} (by simp) 2 hp
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · have hs : costSatisfaction IA 0 {0, 1} = 1 := by
        have : ({0, 1} : Finset (Fin 3)) ∩ IA.approvals 0 = {0} := by decide
        rw [costSatisfaction, this]; simp [costSet, IA, cstA]
      rw [hs] at hlt; simp [IA, cstA] at hlt; norm_num at hlt
    · have hs : costSatisfaction IA 1 {0, 1} = 1 := by
        have : ({0, 1} : Finset (Fin 3)) ∩ IA.approvals 1 = {1} := by decide
        rw [costSatisfaction, this]; simp [costSet, IA, cstA]
      rw [hs] at hlt; simp [IA, cstA] at hlt; norm_num at hlt
  · intro N' hN hun
    obtain ⟨j, hj⟩ := hN
    have := hun j hj
    exact absurd this (by
      rw [Finset.eq_empty_iff_forall_notMem]; push Not
      exact ⟨0, by simp [IB]⟩)
  · intro h
    have hp : (1 : Fin 2) ∈ commonApproved IB {0, 1} \ {0} := by
      simp [commonApproved, IB]
    have hlt := h {0, 1} (by simp) 1 hp
    have hf : (({0} : Finset (Fin 2)).filter fun q => ∃ i ∈ ({0, 1} : Finset (Fin 2)),
        q ∈ IB.approvals i) = {0} := by
      ext q; simp [IB]
    rw [hf] at hlt
    simp [costSet, IB, cstB] at hlt
    norm_num at hlt
