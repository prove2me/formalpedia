-- Prove2me | solution 1 for N4Code.w5_flip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:41.919844+00:00
-- url     : https://prove2.me/submissions/111359ac-0b40-4966-8c30-551cef877847

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col3) :
    w_i C 5 (flipBit t y) = w_i C 5 y := by
  rw [w_i_eq_card_onesOn, w_i_eq_card_onesOn]
  unfold onesOn
  apply congrArg Finset.card
  ext u
  by_cases hut : u = t
  · subst u
    simp [fiber, hcol, colVal_col3, flipBit]
  · simp [hut, flipBit]
end N4Code
