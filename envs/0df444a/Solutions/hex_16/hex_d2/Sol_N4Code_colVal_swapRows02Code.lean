-- Prove2me | solution 1 for N4Code.colVal_swapRows02Code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:22.653228+00:00
-- url     : https://prove2.me/submissions/b7bf24ee-9b44-44d5-a81f-c28c3fcb4f45

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_05.hex_7c.Thm_N4Code_colVal_swapRows02_of_le7
import Theorems.hex_a8.hex_78.Thm_N4Code_Columns07_le7
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (u : Fin n) :
    colVal (swapRows02Code C u) = swapVal02 (colVal (C u)) := by
  have hle : colVal (C u) ≤ 7 := Columns07_le7 C h07 u
  have h := colVal_swapRows02_of_le7 (colVal (C u)) hle
  rw [colOfNat_colVal (C u)] at h
  simpa [swapRows02Code, swapFlip02] using h
end N4Code
