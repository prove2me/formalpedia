-- Prove2me | solution 1 for N4Code.colVal_mem_17_of_columns07_no0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:02.979695+00:00
-- url     : https://prove2.me/submissions/1d86a4c3-0e48-4e1c-9a80-d0e5e7e2863c

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_a8.hex_78.Thm_N4Code_Columns07_le7
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C)
    (h0 : count C 0 = 0) (t : Fin n) : colVal (C t) ∈ ({1,2,3,4,5,6,7} : Finset ℕ) := by
  have hle : colVal (C t) ≤ 7 := Columns07_le7 C h07 t
  have hne : colVal (C t) ≠ 0 := by
    intro h
    have hp : 1 ≤ count C 0 := count_pos_of_colVal C t h
    omega
  have hge : 1 ≤ colVal (C t) := by omega
  simp [Finset.mem_insert, Finset.mem_singleton]
  interval_cases colVal (C t) <;> omega
end N4Code
