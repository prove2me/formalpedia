-- Prove2me | solution 1 for N4Code.row_swapRows02
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:56.819029+00:00
-- url     : https://prove2.me/submissions/b284d1da-1d11-464d-910c-ae3101a39e75

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (j : Fin 4) :
    row (swapRows02Code C) j = wordTransform (Equiv.refl (Fin n)) (swapFlip02 C) (row C (swap02 j)) := by
  funext u
  unfold row swapRows02Code wordTransform rowPermute flipCol colBit
  by_cases h : swapFlip02 C u = true <;> simp [h]
end N4Code
