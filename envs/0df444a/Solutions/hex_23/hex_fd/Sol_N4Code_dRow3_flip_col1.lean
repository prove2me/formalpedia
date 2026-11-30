-- Prove2me | solution 1 for N4Code.dRow3_flip_col1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:51.892425+00:00
-- url     : https://prove2.me/submissions/7850d785-b7e4-4c71-aeea-61429cac9c62

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_7c.hex_2d.Thm_N4Code_dRow_flip_col1_true
import Theorems.hex_52.hex_0a.Thm_N4Code_col1_bit3

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) :
    (y t = true → dRow C 3 (flipBit t y) = dRow C 3 y + 1) ∧
      (y t = false → dRow C 3 (flipBit t y) = dRow C 3 y - 1) := by
  simpa using dRow_flip_col1_true C t y hcol ⟨3, by decide⟩ col1_bit3
end N4Code
