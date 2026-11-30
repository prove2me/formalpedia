-- Prove2me | solution 1 for N4Code.wordFlip01_self_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:27.45801+00:00
-- url     : https://prove2.me/submissions/c8ffcfd0-74b3-4aee-8a71-013089d682dd

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_c6.hex_f8.Thm_N4Code_wordTransform_refl_inv_eq
import Theorems.hex_6a.hex_69.Thm_N4Code_wordTransform_inv_left


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (y : Word n) :
    wordFlip01 C (wordFlip01 C y) = y := by
  unfold wordFlip01
  rw [← wordTransform_refl_inv_eq (swapFlip01 C)]
  exact wordTransform_inv_left (Equiv.refl (Fin n)) (swapFlip01 C) y
end N4Code
