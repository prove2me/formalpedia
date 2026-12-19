-- Prove2me | solution 1 for MixedPB.strong_ejr_plus_strictly_stronger_than_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:12:40.164478+00:00
-- url     : https://prove2.me/submissions/ddf8c5fe-2cdb-40bc-9bab-4f72c6c13976

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

namespace MixedPB
namespace StrongStrict

def appr : Fin 2 → Finset (Fin 2) := fun i => if i = 0 then {0, 1} else {0}
noncomputable def cst : Fin 2 → ℝ := fun p => if p = 0 then 1 else 1 / 2

noncomputable def I0 : Instance 2 (Fin 2) where
  budget := 2
  approvals := appr
  cost := cst
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp [cst]
  support_nonempty := by
    intro p; exact ⟨0, by fin_cases p <;> decide⟩

lemma sup0 : supporters I0 0 = Finset.univ := by
  ext i; fin_cases i <;> decide

lemma sup1 : supporters I0 1 = {0} := by
  ext i; fin_cases i <;> decide

end StrongStrict
end MixedPB

open MixedPB MixedPB.StrongStrict in
theorem solution :
    ∃ (I : Instance 2 (Fin 2)) (Pstar : Finset (Fin 2)),
      ∀ α : ℝ, 1 ≤ α → α < 3 / 2 →
        EJRPlus I α Pstar ∧ ¬ StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ α Pstar := by
  refine ⟨I0, {0}, fun α h1 h2 => ⟨?_, ?_⟩⟩
  · intro N' hN p hp
    simp only [Finset.mem_sdiff, Finset.mem_singleton, commonApproved,
      Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hall, hp0⟩ := hp
    have hp1 : p = 1 := by fin_cases p <;> simp_all
    subst hp1
    have hsub : N' ⊆ {0} := by
      intro i hi
      have := hall i hi
      fin_cases i
      · simp
      · simp [I0, appr] at this
    have hNe : N' = {0} := Finset.Subset.antisymm hsub (by
      obtain ⟨j, hj⟩ := hN
      have := hsub hj
      simp at this; subst this; simpa using hj)
    subst hNe
    refine ⟨0, by simp, ?_⟩
    have hs : costSatisfaction I0 0 {0} = 1 := by
      simp [costSatisfaction, costSet, I0, appr, cst]
    rw [hs]
    simp [I0, cst]
    linarith
  · intro h
    have hp : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    obtain ⟨i, -, hi⟩ := h 1 hp Finset.univ (by rw [sup1]; simp)
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · have hset : (insert (1 : Fin 2) ({0} : Finset (Fin 2))) ∩ I0.approvals 0 = {0, 1} := by
        decide
      rw [hset, Finset.sum_pair (by decide)] at hi
      simp only [strongEJRTerm, sup0, sup1, Finset.univ_inter] at hi
      simp [I0, cst] at hi
      norm_num at hi
      linarith
    · have hset : (insert (1 : Fin 2) ({0} : Finset (Fin 2))) ∩ I0.approvals 1 = {0} := by
        decide
      rw [hset, Finset.sum_singleton] at hi
      simp only [strongEJRTerm, sup0, sup1, Finset.univ_inter] at hi
      simp [I0, cst] at hi
      norm_num at hi
      linarith
