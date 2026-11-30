-- Prove2me | solution 1 for N4Code.lm_caseC_17
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:12:42.70042+00:00
-- url     : https://prove2.me/submissions/4078b278-e8f3-4d78-b20a-f922f2992209

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos
import Theorems.hex_ab.hex_cc.Thm_N4Code_colVal_eq_seven_iff_col7
import Theorems.hex_2e.hex_b9.Thm_N4Code_Y3_empty_iff
import Theorems.hex_3a.hex_53.Thm_N4Code_one_bit_flip
import Theorems.hex_e5.hex_40.Thm_N4Code_one_bit_flip_strict
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
import Theorems.hex_1a.hex_5b.Thm_N4Code_totalCounts_rowPermutedCode_into
import Theorems.hex_95.hex_07.Thm_N4Code_columns07_of_colVal_le7
import Theorems.hex_11.hex_8b.Thm_N4Code_hammingDist_row0_row2_of_types1357
import Theorems.hex_07.hex_b2.Thm_N4Code_hammingDist_row1_row2_of_types1357
import Theorems.hex_2c.hex_39.Thm_N4Code_hammingDist_row2_row3_of_types1357
import Theorems.hex_59.hex_4d.Thm_N4Code_lm_columns17_total
import Theorems.hex_7f.hex_b7.Thm_N4Code_lm_types_1357
import Theorems.hex_7d.hex_62.Thm_N4Code_count_rowPermutedCode_of_1357
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_6f.hex_ce.Thm_N4Code_equivalent_refl
import Theorems.hex_3b.hex_d3.Thm_N4Code_two_bit_flip


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h1pos : 0 < count C 1) (h7pos : 0 < count C 7)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧ (ClassI C' ∨ ClassII C' ∨ ClassIII C') := by
  have h1le : 1 ≤ count C 1 := by omega
  have h7le : 1 ≤ count C 7 := by omega
  rcases exists_col_of_colVal C 1 h1le with ⟨t1, ht1⟩
  rcases exists_col_of_colVal C 7 h7le with ⟨t7, ht7⟩
  have hc1 : C t1 = col1 := (colVal_eq_one_iff_col1 (C t1)).mp ht1
  have hc7 : C t7 = col7 := (colVal_eq_seven_iff_col7 (C t7)).mp ht7
  have htne : t1 ≠ t7 := by
    intro heq
    have hv : colVal (C t1) = 7 := by rw [heq]; exact ht7
    norm_num [ht1] at hv
  let C' : Code n := replaceColumn (replaceColumn C t1 col3) t7 col5
  have hsame : ∀ u : Fin n, u ≠ t1 → u ≠ t7 → C' u = C u := by
    intro u hu1 hu7
    simp [C', replaceColumn, hu1, hu7]
  have h07 : Columns07 C := columns07_of_colVal_le7 C (fun t => (hcols t).2)
  have hb := two_bit_flip C C' t1 t7 htne hc1 hc7 (by simp [C', replaceColumn, htne]) (by simp [C', replaceColumn]) hsame h07
  by_cases hcond : count C 1 = 1 ∧ count C 7 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧
      count C 6 = 0 ∧ (Odd (count C 3) ∨ Odd (count C 5))
  · rcases hcond with ⟨h1eq, h7eq, h2z, h4z, h6z, h35odd⟩
    have htypes1357 : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨ colVal (C u) = 5 ∨ colVal (C u) = 7 :=
      lm_types_1357 C hcols h2z h4z h6z
    have hS1357 : ∀ u : Fin n, colVal (C u) ∈ ({1,3,5,7} : Finset ℕ) := by
      intro u
      rcases htypes1357 u with h1 | h3 | h5 | h7
      · simp [h1]
      · simp [h3]
      · simp [h5]
      · simp [h7]
    by_cases h5o : Odd (count C 5)
    · by_cases h3e : Even (count C 3)
      · -- Class-III-a
        have htot5 : totalCounts C ({1,3,5,6,7} : Finset ℕ) = n := by
          have h17 := lm_columns17_total C hcols
          unfold totalCounts
          simp [Finset.sum_insert, h6z]
          unfold totalCounts at h17
          simp [Finset.sum_insert] at h17
          omega
        exact ⟨C, equivalent_refl C, Or.inr (Or.inr ⟨htot5, Or.inl ⟨h1eq, h7eq, h6z, h3e, h5o⟩⟩)⟩
      · -- |3| odd and |5| odd: the 1→3 flip is strictly better
        have h3o : Odd (count C 3) := Nat.not_even_iff_odd.mp h3e
        rcases exists_col1_of_count_pos C (by omega : 1 ≤ count C 1) with ⟨t, ht1⟩
        let C₁ : Code n := replaceColumn C t col3
        have hcol₁ : C₁ t = col3 := by simp [C₁, replaceColumn]
        have hsame₁ : ∀ u : Fin n, u ≠ t → C₁ u = C u := by
          intro u hu
          simp [C₁, replaceColumn, hu]
        have hwC : Even (hammingDist (row2 C) (row3 C)) := by
          rw [hammingDist_row2_row3_of_types1357 C htypes1357]
          rw [h1eq]
          rcases h5o with ⟨a, ha⟩
          refine ⟨a + 1, by omega⟩
        have hw03 : Even (hammingDist (row0 C) (row2 C)) := by
          rw [hammingDist_row0_row2_of_types1357 C htypes1357]
          rw [h7eq]
          rcases h3o with ⟨a, ha⟩
          refine ⟨a + 1, by omega⟩
        have hw13 : Even (hammingDist (row1 C) (row2 C)) := by
          rw [hammingDist_row1_row2_of_types1357 C htypes1357]
          rcases h3o with ⟨a, ha⟩
          rcases h5o with ⟨b, hb⟩
          refine ⟨a + b + 1, by omega⟩
        have hflip := one_bit_flip C C₁ t ht1 hcol₁ hsame₁ hwC h07
        have hbetter : UniversalBetter C₁ C := hflip.1
        have heqiff : UniversalEqual C₁ C ↔
            (Odd (hammingDist (row0 C) (row2 C)) ∧ Odd (hammingDist (row1 C) (row2 C))) ∨
            (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 5 = 0 ∧
                count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 6)) ∨
            (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 6 = 0 ∧
                count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5)) := hflip.2
        have hne : ¬ UniversalEqual C₁ C := by
          intro heq
          rcases heqiff.mp heq with hi | hii | hiii
          · rcases hi with ⟨hA, hB⟩
            rcases hA with ⟨a, ha⟩
            rcases hw03 with ⟨b, hb⟩
            omega
          · rcases hii with ⟨_h1, _h2, _h4, h5z, _h7, _h3o, _h6o⟩
            rcases h5o with ⟨k, hk⟩
            omega
          · rcases hiii with ⟨_h1, _h2, _h4, _h6, h7z, _h3o, _h5o⟩
            rw [h7eq] at h7z
            norm_num at h7z
        have hnotempty : ¬ ∀ y : Word n, ¬ Y3 C t y := by
          intro hy
          exact hne (heqiff.mpr ((Y3_empty_iff C t ht1 hwC h07).mp hy))
        have hY3 : ∃ y : Word n, Y3 C t y := by
          by_contra hnone
          apply hnotempty
          intro y hy
          exact hnone ⟨y, hy⟩
        have hstrict : UniversalStrictBetter C₁ C :=
          one_bit_flip_strict C C₁ t ht1 hcol₁ hsame₁ hwC hY3
        exfalso
        exact hnoStrict C₁ hstrict
    · -- |5| even: Condition-A forces |3| odd; C is equivalent (rho15, types
      -- 3↔5) to a Class-III-a code
      have h3o : Odd (count C 3) := by
        rcases h35odd with h3o | h5o'
        · exact h3o
        · exact False.elim (h5o h5o')
      have h5e : Even (count C 5) := by
        by_contra hnot
        apply h5o
        exact Nat.not_even_iff_odd.mp hnot
      let D : Code n := rowPermutedCode rho15 C
      have hEq : Equivalent C D := rowPermutedCode_equiv rho15 C
      have hc1D : count D 1 = 1 := by
        rw [count_rowPermutedCode_of_1357 rho15 C 1 1 hS1357 (by
          intro v hv
          simp [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> decide)]
        exact h1eq
      have hc7D : count D 7 = 1 := by
        rw [count_rowPermutedCode_of_1357 rho15 C 7 7 hS1357 (by
          intro v hv
          simp [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> decide)]
        exact h7eq
      have hc6D : count D 6 = 0 := by
        rw [count_rowPermutedCode_of_1357 rho15 C 6 6 hS1357 (by
          intro v hv
          simp [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> decide)]
        exact h6z
      have hc3D : count D 3 = count C 5 := by
        rw [count_rowPermutedCode_of_1357 rho15 C 3 5 hS1357 (by
          intro v hv
          simp [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> decide)]
      have hc5D : count D 5 = count C 3 := by
        rw [count_rowPermutedCode_of_1357 rho15 C 5 3 hS1357 (by
          intro v hv
          simp [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> decide)]
      have htotD : totalCounts D ({1,3,5,6,7} : Finset ℕ) = n := by
        unfold totalCounts
        simp [Finset.sum_insert, hc6D]
        have htotD1357 : totalCounts D ({1,3,5,7} : Finset ℕ) = n := by
          exact totalCounts_rowPermutedCode_into rho15 C ({1,3,5,7} : Finset ℕ) ({1,3,5,7} : Finset ℕ)
            (by
              have h17 := lm_columns17_total C hcols
              unfold totalCounts
              simp [Finset.sum_insert]
              unfold totalCounts at h17
              simp [Finset.sum_insert] at h17
              omega)
            hS1357
            (by
              intro v hv
              simp [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl | rfl <;> decide)
        unfold totalCounts at htotD1357
        simp [Finset.sum_insert] at htotD1357
        omega
      exact ⟨D, hEq, Or.inr (Or.inr ⟨htotD,
        Or.inl ⟨hc1D, hc7D, hc6D, by rwa [hc3D], by rwa [hc5D]⟩⟩)⟩
  · have hstrict : UniversalStrictBetter C' C := hb.2.2.mpr hcond
    exfalso
    exact hnoStrict C' hstrict
end N4Code
