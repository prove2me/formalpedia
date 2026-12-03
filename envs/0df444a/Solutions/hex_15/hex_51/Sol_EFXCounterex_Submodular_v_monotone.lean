-- Prove2me | solution 1 for EFXCounterex.Submodular.v_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:46:07.236148+00:00
-- url     : https://prove2.me/submissions/419393a1-a06c-48d3-afff-d8b7029f6f40

import Mathlib
import Definitions.hex_19.hex_29.Def_LittleCharity_EFX_Setting
import Definitions.hex_ca.hex_32.Def_EFXCounterex_Submodular_Setting
import Definitions.hex_4e.hex_a2.Def_EFXCounterex_Submodular_Instance

set_option autoImplicit false
open EFXCounterex.Submodular

private theorem pair_bounds (i : Fin 3) (k l : GoodKind) :
    1 ≤ pairVal i k l ∧ pairVal i k l ≤ 6 := by
  cases k <;> cases l <;> simp only [pairVal] <;> (try split_ifs) <;> omega

private theorem u_nonneg (i : Fin 3) (S : Finset (Fin 8)) : 0 ≤ u i S := by
  unfold u
  split_ifs <;> positivity

private theorem u_le_six (i : Fin 3) (S : Finset (Fin 8)) : u i S ≤ 6 := by
  unfold u
  split_ifs
  · norm_num
  · norm_num
  · have h : S.offDiag.sup (fun p => pairVal i (kind p.1) (kind p.2)) ≤ 6 :=
      Finset.sup_le fun p _ => (pair_bounds i (kind p.1) (kind p.2)).2
    exact_mod_cast h

private theorem one_le_u (i : Fin 3) (S : Finset (Fin 8)) (hS : S.Nonempty) :
    1 ≤ u i S := by
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hzero : S.card ≠ 0 := by omega
  by_cases hone : S.card = 1
  · simp [u, hzero, hone]
  have htwo : 1 < S.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
  have hp : (a, b) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
  have h : 1 ≤ S.offDiag.sup (fun p => pairVal i (kind p.1) (kind p.2)) :=
    (pair_bounds i (kind a) (kind b)).1.trans
      (Finset.le_sup (f := fun p : Fin 8 × Fin 8 => pairVal i (kind p.1) (kind p.2)) hp)
  simp only [u, if_neg hzero, if_neg hone]
  exact_mod_cast h

private theorem u_mono (i : Fin 3) (S T : Finset (Fin 8)) (hST : S ⊆ T) :
    u i S ≤ u i T := by
  have hcard : S.card ≤ T.card := Finset.card_le_card hST
  by_cases hzero : S.card = 0
  · simpa only [u, if_pos hzero] using u_nonneg i T
  by_cases hone : S.card = 1
  · have ht : T.Nonempty := Finset.card_pos.mp (by omega)
    simpa only [u, if_neg hzero, if_pos hone] using one_le_u i T ht
  have htzero : T.card ≠ 0 := by omega
  have htone : T.card ≠ 1 := by omega
  simp only [u, if_neg hzero, if_neg hone, if_neg htzero, if_neg htone]
  exact_mod_cast (Finset.sup_mono (f := fun p => pairVal i (kind p.1) (kind p.2))
    (Finset.offDiag_mono hST))

theorem solution : ∀ i : Fin 3, IsMonotone (v i) := by
  classical
  intro i S T hST
  have hex_mono :
      (∃ U ∈ S.powerset, IsExceptionalTriple i U) →
        (∃ U ∈ T.powerset, IsExceptionalTriple i U) := by
    rintro ⟨U, hU, hEx⟩
    exact ⟨U, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hU).trans hST), hEx⟩
  by_cases ht : ∃ U ∈ T.powerset, IsExceptionalTriple i U
  · by_cases hs : ∃ U ∈ S.powerset, IsExceptionalTriple i U
    · simp only [v, if_pos hs, if_pos ht, le_refl]
    · simp only [v, if_neg hs, if_pos ht]
      exact (u_le_six i S).trans (by norm_num)
  · have hs : ¬ ∃ U ∈ S.powerset, IsExceptionalTriple i U := fun h => ht (hex_mono h)
    simpa only [v, if_neg hs, if_neg ht] using u_mono i S T hST
