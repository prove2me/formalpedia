-- Prove2me | solution 1 for N4Code.eliminate_type7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:34:19.177336+00:00
-- url     : https://prove2.me/submissions/00f017cd-3e7d-4dc0-9071-a5f856205e71

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
import Theorems.hex_ec.hex_c2.Thm_N4Code_universalBetter_of_equal_right
import Theorems.hex_57.hex_ac.Thm_N4Code_count_rowPermutedCode_of_set
import Theorems.hex_51.hex_64.Thm_N4Code_hmaps_swap23_2_to_1
import Theorems.hex_53.hex_ad.Thm_N4Code_hmaps_swap23_7_to_7
import Theorems.hex_2b.hex_cb.Thm_N4Code_hmaps_swap23_0_to_0
import Theorems.hex_eb.hex_e7.Thm_N4Code_hmaps_swap13_4_to_1
import Theorems.hex_3c.hex_f4.Thm_N4Code_hmaps_swap13_7_to_7
import Theorems.hex_a9.hex_1d.Thm_N4Code_hmaps_swap13_0_to_0
import Theorems.hex_60.hex_c7.Thm_N4Code_columns07_rowPermutedCode_of_fix0
import Theorems.hex_97.hex_04.Thm_N4Code_swap23_0
import Theorems.hex_4d.hex_d9.Thm_N4Code_swap13_0
import Theorems.hex_34.hex_fc.Thm_N4Code_colVal_mem_17_of_columns07_no0
import Theorems.hex_cb.hex_ca.Thm_N4Code_totalCounts_16_of_columns07
import Theorems.hex_2a.hex_7e.Thm_N4Code_convert7to1Code_equiv
import Theorems.hex_c4.hex_e1.Thm_N4Code_colVal_convert7to1Code_of_3567
import Theorems.hex_9f.hex_12.Thm_N4Code_totalCounts_16_of_mem1356
import Theorems.hex_b8.hex_08.Thm_N4Code_pair17_step
import Theorems.hex_9e.hex_c8.Thm_N4Code_universalBetter_refl
import Theorems.hex_87.hex_40.Thm_N4Code_universalBetter_trans
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (h0 : count C 0 = 0) :
    ∃ C' : Code n, UniversalBetter C' C ∧ totalCounts C' {1,2,3,4,5,6} = n := by
  let P : ℕ → Prop := fun m => ∀ C₀ : Code n, Columns07 C₀ → count C₀ 0 = 0 → count C₀ 7 = m →
      ∃ C' : Code n, UniversalBetter C' C₀ ∧ totalCounts C' {1,2,3,4,5,6} = n
  have hP : ∀ m : ℕ, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro C₀ h07₀ h0₀ h7₀
      by_cases hz : count C₀ 7 = 0
      · refine ⟨C₀, universalBetter_refl C₀, ?_⟩
        exact totalCounts_16_of_columns07 C₀ h07₀ h0₀ hz
      · have h7pos : 0 < count C₀ 7 := by omega
        by_cases h1 : 0 < count C₀ 1
        · rcases pair17_step C₀ h07₀ h1 h7pos with ⟨C₁, hb, h07₁, h0₁, h7₁⟩
          have h0₁' : count C₁ 0 = 0 := by rw [h0₁, h0₀]
          have hlt : count C₁ 7 < m := by omega
          rcases ih (count C₁ 7) hlt C₁ h07₁ h0₁' rfl with ⟨C', hb', htot⟩
          exact ⟨C', universalBetter_trans hb' hb, htot⟩
        · have h1z : count C₀ 1 = 0 := by omega
          by_cases h2 : 0 < count C₀ 2
          · let D : Code n := rowPermutedCode swap23 C₀
            have hEqDC : UniversalEqual D C₀ := universalEqual_of_equivalent C₀ D (rowPermutedCode_equiv swap23 C₀)
            have hS : ∀ t : Fin n, colVal (C₀ t) ∈ ({1,2,3,4,5,6,7} : Finset ℕ) :=
              colVal_mem_17_of_columns07_no0 C₀ h07₀ h0₀
            have h07D : Columns07 D := columns07_rowPermutedCode_of_fix0 swap23 C₀ h07₀ swap23_0
            have hc0 : count D 0 = count C₀ 0 := count_rowPermutedCode_of_set swap23 C₀ {1,2,3,4,5,6,7} 0 0 hS (hmaps_swap23_0_to_0)
            have hc1 : count D 1 = count C₀ 2 := count_rowPermutedCode_of_set swap23 C₀ {1,2,3,4,5,6,7} 1 2 hS (hmaps_swap23_2_to_1)
            have hc7 : count D 7 = count C₀ 7 := count_rowPermutedCode_of_set swap23 C₀ {1,2,3,4,5,6,7} 7 7 hS (hmaps_swap23_7_to_7)
            have h0D : count D 0 = 0 := by rw [hc0, h0₀]
            have h1D : 0 < count D 1 := by rw [hc1]; exact h2
            have h7D : 0 < count D 7 := by rw [hc7]; exact h7pos
            rcases pair17_step D h07D h1D h7D with ⟨C₁, hb, h07₁, h0₁, h7₁⟩
            have hbC : UniversalBetter C₁ C₀ := universalBetter_of_equal_right C₁ D C₀ hb hEqDC
            have h0₁' : count C₁ 0 = 0 := by rw [h0₁, h0D]
            have hlt : count C₁ 7 < m := by omega
            rcases ih (count C₁ 7) hlt C₁ h07₁ h0₁' rfl with ⟨C', hb', htot⟩
            exact ⟨C', universalBetter_trans hb' hbC, htot⟩
          · by_cases h4 : 0 < count C₀ 4
            · let D : Code n := rowPermutedCode swap13 C₀
              have hEqDC : UniversalEqual D C₀ := universalEqual_of_equivalent C₀ D (rowPermutedCode_equiv swap13 C₀)
              have hS : ∀ t : Fin n, colVal (C₀ t) ∈ ({1,2,3,4,5,6,7} : Finset ℕ) :=
                colVal_mem_17_of_columns07_no0 C₀ h07₀ h0₀
              have h07D : Columns07 D := columns07_rowPermutedCode_of_fix0 swap13 C₀ h07₀ swap13_0
              have hc0 : count D 0 = count C₀ 0 := count_rowPermutedCode_of_set swap13 C₀ {1,2,3,4,5,6,7} 0 0 hS (hmaps_swap13_0_to_0)
              have hc1 : count D 1 = count C₀ 4 := count_rowPermutedCode_of_set swap13 C₀ {1,2,3,4,5,6,7} 1 4 hS (hmaps_swap13_4_to_1)
              have hc7 : count D 7 = count C₀ 7 := count_rowPermutedCode_of_set swap13 C₀ {1,2,3,4,5,6,7} 7 7 hS (hmaps_swap13_7_to_7)
              have h0D : count D 0 = 0 := by rw [hc0, h0₀]
              have h1D : 0 < count D 1 := by rw [hc1]; exact h4
              have h7D : 0 < count D 7 := by rw [hc7]; exact h7pos
              rcases pair17_step D h07D h1D h7D with ⟨C₁, hb, h07₁, h0₁, h7₁⟩
              have hbC : UniversalBetter C₁ C₀ := universalBetter_of_equal_right C₁ D C₀ hb hEqDC
              have h0₁' : count C₁ 0 = 0 := by rw [h0₁, h0D]
              have hlt : count C₁ 7 < m := by omega
              rcases ih (count C₁ 7) hlt C₁ h07₁ h0₁' rfl with ⟨C', hb', htot⟩
              exact ⟨C', universalBetter_trans hb' hbC, htot⟩
            · have h2z : count C₀ 2 = 0 := by omega
              have h4z : count C₀ 4 = 0 := by omega
              let D : Code n := convert7to1Code C₀
              have hEqDC : UniversalEqual D C₀ := universalEqual_of_equivalent C₀ D (convert7to1Code_equiv C₀)
              have htotD : totalCounts D {1,2,3,4,5,6} = n := by
                apply totalCounts_16_of_mem1356 D
                intro t
                exact colVal_convert7to1Code_of_3567 C₀ h07₀ h0₀ h1z h2z h4z t
              refine ⟨D, ?_, htotD⟩
              intro ε hε0 hε1
              exact le_of_eq (hEqDC ε hε0 hε1).symm
  exact hP (count C 7) C h07 h0 rfl
end N4Code
