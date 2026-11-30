-- Prove2me | solution 1 for N4Code.swapRows02Code_columns07
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:52.495684+00:00
-- url     : https://prove2.me/submissions/deeed74f-6e63-47e7-b661-b441ddfd1a97

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_93.hex_98.Thm_N4Code_testBit3_eq_false_of_le7
import Theorems.hex_16.hex_d2.Thm_N4Code_colVal_swapRows02Code
import Theorems.hex_7a.hex_14.Thm_N4Code_swapVal02_le7
import Theorems.hex_a8.hex_78.Thm_N4Code_Columns07_le7
import Theorems.hex_15.hex_cf.Thm_N4Code_colBit_eq_testBit


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) :
    Columns07 (swapRows02Code C) := by
  intro u
  change colBit ⟨0, by decide⟩ (swapRows02Code C u) = false
  rw [colBit_eq_testBit]
  norm_num
  rw [colVal_swapRows02Code C h07 u]
  exact testBit3_eq_false_of_le7 (swapVal02 (colVal (C u)))
    (swapVal02_le7 (colVal (C u)) (Columns07_le7 C h07 u))
end N4Code
