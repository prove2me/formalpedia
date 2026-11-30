-- Prove2me | solution 1 for N4Code.Y3_empty_swapRows01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:17.322597+00:00
-- url     : https://prove2.me/submissions/78b3cae7-4616-457f-995c-1a851f6bbacd

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_38.hex_68.Thm_N4Code_wordFlip01_self_inverse
import Theorems.hex_b8.hex_e0.Thm_N4Code_Y3_swapRows01_iff

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n) (hcol : C t = col1) :
    (∀ y : Word n, ¬ Y3 (swapRows01Code C) t y) ↔ (∀ y : Word n, ¬ Y3 C t y) := by
  constructor
  · intro h y hy
    exact h (wordFlip01 C y) ((Y3_swapRows01_iff C h07 t hcol y).1 hy)
  · intro h y hy
    have hy0 : Y3 (swapRows01Code C) t (wordFlip01 C (wordFlip01 C y)) := by
      rw [wordFlip01_self_inverse C y]
      exact hy
    have hyC : Y3 C t (wordFlip01 C y) := (Y3_swapRows01_iff C h07 t hcol (wordFlip01 C y)).2 hy0
    exact h (wordFlip01 C y) hyC
end N4Code
