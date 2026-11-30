-- Prove2me | solution 1 for N4Code.dO_swapRows01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:50.921888+00:00
-- url     : https://prove2.me/submissions/bab576d9-5c90-4379-903a-6088a40bbf45

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_b4.hex_5b.Thm_N4Code_swap01_apply0
import Theorems.hex_cf.hex_1a.Thm_N4Code_swap01_apply1
import Theorems.hex_d0.hex_10.Thm_N4Code_swap01_apply3
import Theorems.hex_ac.hex_ae.Thm_N4Code_dRow_swapRows01

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (y : Word n) :
    dO (swapRows01Code C) (wordFlip01 C y) = dO C y := by
  unfold dO
  change min (dRow (swapRows01Code C) 0 (wordFlip01 C y))
      (min (dRow (swapRows01Code C) 1 (wordFlip01 C y)) (dRow (swapRows01Code C) 3 (wordFlip01 C y))) =
    min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y))
  rw [dRow_swapRows01 C h07 0 y, dRow_swapRows01 C h07 1 y, dRow_swapRows01 C h07 3 y,
    swap01_apply0, swap01_apply1, swap01_apply3]
  ac_rfl
end N4Code
