-- Prove2me | solution 1 for N4Code.row_swapRows01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:02.62022+00:00
-- url     : https://prove2.me/submissions/79937921-5d49-4916-8e95-2c9c89a0bea0

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (j : Fin 4) :
    row (swapRows01Code C) j = wordTransform (Equiv.refl (Fin n)) (swapFlip01 C) (row C (swap01 j)) := by
  funext u
  unfold row swapRows01Code wordTransform rowPermute flipCol colBit
  by_cases h : swapFlip01 C u = true <;> simp [h]
end N4Code
