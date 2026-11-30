-- Prove2me | solution 1 for N4Code.only_types_13456
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:54.803787+00:00
-- url     : https://prove2.me/submissions/2fa18e0b-d633-4a29-b419-eedcf8948b1b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
import Theorems.hex_5d.hex_a7.Thm_N4Code_step_12
import Theorems.hex_7f.hex_fe.Thm_N4Code_universalBetter_of_equal_left
import Theorems.hex_1a.hex_5b.Thm_N4Code_totalCounts_rowPermutedCode_into
import Theorems.hex_f9.hex_a9.Thm_N4Code_hcol_mem_2356_of_16
import Theorems.hex_ce.hex_79.Thm_N4Code_hcol_mem_3456_of_16
import Theorems.hex_11.hex_76.Thm_N4Code_hmaps_rho26_2356_to_1356
import Theorems.hex_cc.hex_3f.Thm_N4Code_hmaps_rho13_3456_to_1356
import Theorems.hex_27.hex_74.Thm_N4Code_totalCounts_2356_of_16
import Theorems.hex_69.hex_4b.Thm_N4Code_totalCounts_3456_of_16
import Theorems.hex_12.hex_14.Thm_N4Code_totalCounts_1356_of_16
import Theorems.hex_32.hex_92.Thm_N4Code_interchange_step_15
import Theorems.hex_a7.hex_a1.Thm_N4Code_interchange_step_13
import Theorems.hex_9e.hex_c8.Thm_N4Code_universalBetter_refl
import Theorems.hex_87.hex_40.Thm_N4Code_universalBetter_trans
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (h : totalCounts C {1, 2, 3, 4, 5, 6} = n) :
    ∃ C' : Code n, UniversalBetter C' C ∧ totalCounts C' {1, 3, 5, 6} = n := by
  let P : ℕ → Prop := fun m => ∀ C₀ : Code n, totalCounts C₀ {1,2,3,4,5,6} = n →
    count C₀ 1 + count C₀ 2 + count C₀ 4 = m → ∃ C' : Code n, UniversalBetter C' C₀ ∧ totalCounts C' {1,3,5,6} = n
  have hP : ∀ m : ℕ, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro C₀ htot hmeas
      by_cases h12 : 0 < count C₀ 1 ∧ 0 < count C₀ 2
      · rcases step_12 C₀ htot h12.1 h12.2 with ⟨C₁, hb₁, ht₁, hm₁⟩
        have hm₁' : count C₁ 1 + count C₁ 2 + count C₁ 4 < m := by
          rw [hmeas] at hm₁
          exact hm₁
        rcases ih (count C₁ 1 + count C₁ 2 + count C₁ 4) hm₁' C₁ ht₁ rfl with ⟨C', hb', ht'⟩
        exact ⟨C', universalBetter_trans hb' hb₁, ht'⟩
      · by_cases h14 : 0 < count C₀ 1 ∧ 0 < count C₀ 4
        · rcases interchange_step_15 C₀ htot h14.1 h14.2 with ⟨C₁, hb₁, ht₁, hm₁⟩
          have hm₁' : count C₁ 1 + count C₁ 2 + count C₁ 4 < m := by
            rw [hmeas] at hm₁
            exact hm₁
          rcases ih (count C₁ 1 + count C₁ 2 + count C₁ 4) hm₁' C₁ ht₁ rfl with ⟨C', hb', ht'⟩
          exact ⟨C', universalBetter_trans hb' hb₁, ht'⟩
        · by_cases h24 : 0 < count C₀ 2 ∧ 0 < count C₀ 4
          · rcases interchange_step_13 C₀ htot h24.1 h24.2 with ⟨C₁, hb₁, ht₁, hm₁⟩
            have hm₁' : count C₁ 1 + count C₁ 2 + count C₁ 4 < m := by
              rw [hmeas] at hm₁
              exact hm₁
            rcases ih (count C₁ 1 + count C₁ 2 + count C₁ 4) hm₁' C₁ ht₁ rfl with ⟨C', hb', ht'⟩
            exact ⟨C', universalBetter_trans hb' hb₁, ht'⟩
          · by_cases h1 : 0 < count C₀ 1
            · have h2z : count C₀ 2 = 0 := by omega
              have h4z : count C₀ 4 = 0 := by omega
              refine ⟨C₀, universalBetter_refl C₀, ?_⟩
              exact totalCounts_1356_of_16 C₀ htot h2z h4z
            · by_cases h2 : 0 < count C₀ 2
              · have h1z : count C₀ 1 = 0 := by omega
                have h4z : count C₀ 4 = 0 := by omega
                let C' := rowPermutedCode rho26 C₀
                refine ⟨C', ?_, ?_⟩
                · exact universalBetter_of_equal_left C' C₀ C₀ (universalEqual_of_equivalent C₀ C' (rowPermutedCode_equiv rho26 C₀)) (universalBetter_refl C₀)
                · exact totalCounts_rowPermutedCode_into rho26 C₀ {2,3,5,6} {1,3,5,6}
                    (totalCounts_2356_of_16 C₀ htot h1z h4z)
                    (hcol_mem_2356_of_16 C₀ htot h1z h4z) hmaps_rho26_2356_to_1356
              · by_cases h4 : 0 < count C₀ 4
                · have h1z : count C₀ 1 = 0 := by omega
                  have h2z : count C₀ 2 = 0 := by omega
                  let C' := rowPermutedCode rho13 C₀
                  refine ⟨C', ?_, ?_⟩
                  · exact universalBetter_of_equal_left C' C₀ C₀ (universalEqual_of_equivalent C₀ C' (rowPermutedCode_equiv rho13 C₀)) (universalBetter_refl C₀)
                  · exact totalCounts_rowPermutedCode_into rho13 C₀ {3,4,5,6} {1,3,5,6}
                      (totalCounts_3456_of_16 C₀ htot h1z h2z)
                      (hcol_mem_3456_of_16 C₀ htot h1z h2z) hmaps_rho13_3456_to_1356
                · have h1z : count C₀ 1 = 0 := by omega
                  have h2z : count C₀ 2 = 0 := by omega
                  have h4z : count C₀ 4 = 0 := by omega
                  refine ⟨C₀, universalBetter_refl C₀, ?_⟩
                  exact totalCounts_1356_of_16 C₀ htot h2z h4z
  exact hP (count C 1 + count C 2 + count C 4) C h rfl
end N4Code
