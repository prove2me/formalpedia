-- Prove2me | solution 2 for EFXCounterex.Submodular.v_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:46:27.199485+00:00
-- url     : https://prove2.me/submissions/fa50c45a-e8fe-4148-a42e-b48d7168ea2e

import Definitions.hex_19.hex_29.Def_LittleCharity_EFX_Setting
import Definitions.hex_ca.hex_32.Def_EFXCounterex_Submodular_Setting
import Definitions.hex_4e.hex_a2.Def_EFXCounterex_Submodular_Instance

set_option autoImplicit false
set_option maxHeartbeats 1200000

open EFXCounterex.Submodular

private theorem pairVal_bounds (i : Fin 3) (a b : GoodKind) :
    1 ≤ pairVal i a b ∧ pairVal i a b ≤ 6 := by
  cases a <;> cases b <;> simp only [pairVal]
  all_goals (try split_ifs) <;> omega

private theorem u_bounds (i : Fin 3) (S : Finset (Fin 8)) :
    0 ≤ u i S ∧ u i S ≤ 6 := by
  unfold u
  split_ifs
  · norm_num
  · norm_num
  · constructor
    · positivity
    · have hs : S.offDiag.sup (fun p : Fin 8 × Fin 8 => pairVal i (kind p.1) (kind p.2)) ≤ (6 : ℕ) :=
        Finset.sup_le (fun p _ => (pairVal_bounds i (kind p.1) (kind p.2)).2)
      exact_mod_cast hs

private theorem u_mono (i : Fin 3) {S T : Finset (Fin 8)} (hST : S ⊆ T) :
    u i S ≤ u i T := by
  have hcard := Finset.card_le_card hST
  by_cases hS0 : S.card = 0
  · simpa [u, hS0] using (u_bounds i T).1
  have hT0 : T.card ≠ 0 := by omega
  by_cases hS1 : S.card = 1
  · by_cases hT1 : T.card = 1
    · simp [u, hS0, hT0, hS1, hT1]
    · have hT2 : 1 < T.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hT2
      have hp : (a, b) ∈ T.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
      have hsup : 1 ≤ T.offDiag.sup (fun p => pairVal i (kind p.1) (kind p.2)) :=
        Finset.le_sup_of_le hp (pairVal_bounds i (kind a) (kind b)).1
      simpa only [u, if_neg hS0, if_pos hS1, if_neg hT0, if_neg hT1] using
        (show (1 : ℝ) ≤ ((T.offDiag.sup (fun p => pairVal i (kind p.1) (kind p.2)) : ℕ) : ℝ) by
          exact_mod_cast hsup)
  · have hT1 : T.card ≠ 1 := by omega
    simp only [u, if_neg hS0, if_neg hS1, if_neg hT0, if_neg hT1]
    have hs : S.offDiag.sup (fun p : Fin 8 × Fin 8 => pairVal i (kind p.1) (kind p.2)) ≤
        T.offDiag.sup (fun p : Fin 8 × Fin 8 => pairVal i (kind p.1) (kind p.2)) :=
      Finset.sup_mono (Finset.offDiag_mono hST)
    exact_mod_cast hs

theorem solution : ∀ i : Fin 3, IsMonotone (v i) := by
  intro i S T hST
  have hex : (∃ U ∈ S.powerset, IsExceptionalTriple i U) →
      ∃ U ∈ T.powerset, IsExceptionalTriple i U := by
    rintro ⟨U, hU, he⟩
    exact ⟨U, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hU).trans hST), he⟩
  unfold v
  split_ifs with hS hT
  · exact le_rfl
  · exact False.elim (hT (hex hS))
  · exact le_trans (u_bounds i S).2 (by norm_num)
  · exact u_mono i hST
