-- Prove2me | solution 1 for N4Code.Y3_empty_iff_cond3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:53.213493+00:00
-- url     : https://prove2.me/submissions/3a26a68e-7592-4ad6-b5f4-ff94e8b771c3

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_d9.hex_ac.Thm_N4Code_Y3_empty_of_cond3
import Theorems.hex_51.hex_11.Thm_N4Code_Y3_empty_iff_cond2
import Theorems.hex_82.hex_0d.Thm_N4Code_swapRows01Code_columns07
import Theorems.hex_4b.hex_6b.Thm_N4Code_swapRows01Code_col1
import Theorems.hex_89.hex_6c.Thm_N4Code_count_swapRows01Code
import Theorems.hex_50.hex_d2.Thm_N4Code_hammingDist_row0_row2_swapRows01
import Theorems.hex_21.hex_64.Thm_N4Code_hammingDist_row2_row3_swapRows01
import Theorems.hex_18.hex_65.Thm_N4Code_Y3_empty_swapRows01

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (hcol : C t = col1) (h07 : Columns07 C)
    (_hOdd13 : Odd (hammingDist (row0 C) (row2 C)))
    (hEven12 : Even (hammingDist (row1 C) (row2 C)))
    (heven : Even (hammingDist (row2 C) (row3 C))) :
    (∀ y : Word n, ¬ Y3 C t y) ↔
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 6 = 0 ∧
        count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5)) := by
  let Ct : Code n := swapRows01Code C
  constructor
  · intro h
    have hcol_t : Ct t = col1 := swapRows01Code_col1 C h07 t hcol
    have h07_t : Columns07 Ct := swapRows01Code_columns07 C h07
    have hEven13_t : Even (hammingDist (row0 Ct) (row2 Ct)) := by
      rw [hammingDist_row0_row2_swapRows01 C]
      exact hEven12
    have heven_t : Even (hammingDist (row2 Ct) (row3 Ct)) := by
      rw [hammingDist_row2_row3_swapRows01 C]
      exact heven
    have hY3 : ∀ y : Word n, ¬ Y3 Ct t y := (Y3_empty_swapRows01 C h07 t hcol).2 h
    have hcond2 := (Y3_empty_iff_cond2 Ct t hcol_t h07_t hEven13_t heven_t).1 hY3
    rcases hcond2 with ⟨hc1, hc2, hc4, hc5, hc7, hc3o, hc6o⟩
    have h1' : count C 1 = 1 := by
      have hEq : count Ct 1 = count C (swapVal01 1) := count_swapRows01Code C h07 1
      rw [hEq] at hc1
      simpa [swapVal01] using hc1
    have h2' : count C 2 = 0 := by
      have hEq : count Ct 2 = count C (swapVal01 2) := count_swapRows01Code C h07 2
      rw [hEq] at hc2
      simpa [swapVal01] using hc2
    have h4' : count C 4 = 0 := by
      have hEq : count Ct 7 = count C (swapVal01 7) := count_swapRows01Code C h07 7
      rw [hEq] at hc7
      simpa [swapVal01] using hc7
    have h6' : count C 6 = 0 := by
      have hEq : count Ct 5 = count C (swapVal01 5) := count_swapRows01Code C h07 5
      rw [hEq] at hc5
      simpa [swapVal01] using hc5
    have h7' : count C 7 = 0 := by
      have hEq : count Ct 4 = count C (swapVal01 4) := count_swapRows01Code C h07 4
      rw [hEq] at hc4
      simpa [swapVal01] using hc4
    have h3o' : Odd (count C 3) := by
      have hEq : count Ct 3 = count C (swapVal01 3) := count_swapRows01Code C h07 3
      rw [hEq] at hc3o
      simpa [swapVal01] using hc3o
    have h5o' : Odd (count C 5) := by
      have hEq : count Ct 6 = count C (swapVal01 6) := count_swapRows01Code C h07 6
      rw [hEq] at hc6o
      simpa [swapVal01] using hc6o
    exact ⟨h1', h2', h4', h6', h7', h3o', h5o'⟩
  · intro hiii
    rcases hiii with ⟨h1, h2, h4, h6, h7, h3o, h5o⟩
    exact Y3_empty_of_cond3 C t hcol h07 h1 h2 h4 h6 h7 h3o h5o
end N4Code
