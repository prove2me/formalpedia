-- Prove2me | solution 1 for N4Code.flipHighColumns_mem17
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:22.731804+00:00
-- url     : https://prove2.me/submissions/cd0d4e22-7078-4d93-8be3-fc2615a48bf5

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_8e.hex_64.Thm_N4Code_colVal_flipCol


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 14) (t : Fin n) :
    colVal (flipHighColumns C t) ∈ ({1,2,3,4,5,6,7} : Finset ℕ) := by
  have hc := hcols t
  by_cases h7 : 7 < colVal (C t)
  · have hcv : colVal (flipHighColumns C t) = 15 - colVal (C t) := by
      unfold flipHighColumns
      simp [h7, colVal_flipCol]
    rw [hcv]
    have hle : colVal (C t) ≤ 14 := hc.2
    have hge : 8 ≤ colVal (C t) := by omega
    simp [Finset.mem_insert, Finset.mem_singleton]
    omega
  · have hcv : colVal (flipHighColumns C t) = colVal (C t) := by
      unfold flipHighColumns
      simp [h7]
    rw [hcv]
    have hge : 1 ≤ colVal (C t) := hc.1
    have hle : colVal (C t) ≤ 7 := by omega
    simp [Finset.mem_insert, Finset.mem_singleton]
    omega
end N4Code
