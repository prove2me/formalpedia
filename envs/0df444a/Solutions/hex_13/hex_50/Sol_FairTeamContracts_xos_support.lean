-- Prove2me | solution 1 for FairTeamContracts.xos_support
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:19:39.449827+00:00
-- url     : https://prove2.me/submissions/be210577-ae1e-4794-82b4-c5203bc5d74d

import Definitions.hex_62.hex_49.Def_FairTeamContracts_IsSuccessFn
import Definitions.hex_3e.hex_48.Def_FairTeamContracts_marg
import Definitions.hex_a0.hex_62.Def_SubsamplingSM_Offline_IsSubmodular

set_option autoImplicit false

open FairTeamContracts

theorem solution {n : ℕ} (f : Finset (Fin n) → ℝ)
    (hf : IsSuccessFn f) (hsub : SubsamplingSM.Offline.IsSubmodular f) (S : Finset (Fin n)) :
    ∃ a : Fin n → ℝ, ∑ i ∈ S, a i = f S ∧ (∀ T ⊆ S, ∑ i ∈ T, a i ≤ f T) ∧
      (∀ i ∈ S, marg f i S ≤ a i) ∧ ∀ i, 0 ≤ a i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_, ?_, ?_, fun _ => le_rfl⟩
    · simp [hf.2.1]
    · intro T hT
      have hT0 : T = ∅ := Finset.subset_empty.mp hT
      simp [hT0, hf.2.1]
    · intro i hi
      exact (Finset.notMem_empty i hi).elim
  | @insert e S he ih =>
    obtain ⟨a, hsum, hdom, hmarg, hnonneg⟩ := ih
    let d : ℝ := f (insert e S) - f S
    have hd : 0 ≤ d := sub_nonneg.mpr (hf.1 S (insert e S) (Finset.subset_insert _ _))
    refine ⟨Function.update a e d, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert he, Function.update_self, Finset.sum_update_of_notMem he, hsum]
      dsimp [d]
      ring
    · intro T hT
      by_cases heT : e ∈ T
      · have hTS : T.erase e ⊆ S := by
          intro j hj
          obtain ⟨hje, hjT⟩ := Finset.mem_erase.mp hj
          rcases Finset.mem_insert.mp (hT hjT) with hjeq | hjS
          · exact (hje hjeq).elim
          · exact hjS
        have hDR := hsub (T.erase e) S e hTS he
        rw [Finset.insert_erase heT] at hDR
        have hsumT := hdom (T.erase e) hTS
        rw [Finset.sum_update_of_mem heT, Finset.sdiff_singleton_eq_erase]
        dsimp [d]
        linarith
      · have hTS : T ⊆ S := by
          intro j hj
          rcases Finset.mem_insert.mp (hT hj) with rfl | hjS
          · exact (heT hj).elim
          · exact hjS
        rw [Finset.sum_update_of_notMem heT]
        exact hdom T hTS
    · intro i hi
      by_cases hie : i = e
      · subst i
        simp [marg, he, d]
      · have hiS : i ∈ S := (Finset.mem_insert.mp hi).resolve_left hie
        have hES : S.erase i ⊆ (insert e S).erase i :=
          Finset.erase_subset_erase i (Finset.subset_insert e S)
        have hDR := hsub (S.erase i) ((insert e S).erase i) i hES (Finset.notMem_erase _ _)
        rw [Finset.insert_erase hi, Finset.insert_erase hiS] at hDR
        rw [Function.update_of_ne hie]
        exact hDR.trans (hmarg i hiS)
    · intro i
      by_cases hie : i = e
      · simpa [hie] using hd
      · simpa [Function.update_of_ne hie] using hnonneg i
