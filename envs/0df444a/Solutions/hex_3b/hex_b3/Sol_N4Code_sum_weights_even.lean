-- Prove2me | solution 1 for N4Code.sum_weights_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:21.175304+00:00
-- url     : https://prove2.me/submissions/752c87ac-af91-4397-afdc-a56ae25b3a2a

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_30.hex_a8.Thm_N4Code_hammingDist_row2_row3_eq
import Theorems.hex_53.hex_60.Thm_N4Code_hammingDist_row1_row3_eq
import Theorems.hex_f7.hex_70.Thm_N4Code_Columns07_of_types16
import Theorems.hex_7e.hex_df.Thm_N4Code_hammingDist_row1_row2_eq


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n) :
    Even (hammingDist (row1 C) (row2 C) + hammingDist (row2 C) (row3 C) + hammingDist (row1 C) (row3 C)) := by
  have h07 : Columns07 C := Columns07_of_types16 C h
  rw [hammingDist_row1_row2_eq C h07, hammingDist_row2_row3_eq C h07, hammingDist_row1_row3_eq C h07]
  have hcounts := by simpa [totalCounts, Finset.sum_insert] using h
  exact ⟨n, by omega⟩
end N4Code
