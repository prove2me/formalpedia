-- Prove2me | solution 1 for N4Code.dPp_eq_col1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:52.679911+00:00
-- url     : https://prove2.me/submissions/e0726733-3634-46d8-95bc-d5398a9165a1

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_81.hex_09.Thm_N4Code_dRow2_flip_col1

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col1) :
    (y t = true → dPp C t y = dP C y - 1) ∧
      (y t = false → dPp C t y = dP C y + 1) := by
  constructor
  · intro hyt
    have h := (dRow2_flip_col1 C t y hcol).1 hyt
    unfold dPp dP
    change dRow C ⟨2, by decide⟩ (flipBit t y) = dRow C ⟨2, by decide⟩ y - 1
    exact h
  · intro hyt
    have h := (dRow2_flip_col1 C t y hcol).2 hyt
    unfold dPp dP
    change dRow C ⟨2, by decide⟩ (flipBit t y) = dRow C ⟨2, by decide⟩ y + 1
    exact h
end N4Code
