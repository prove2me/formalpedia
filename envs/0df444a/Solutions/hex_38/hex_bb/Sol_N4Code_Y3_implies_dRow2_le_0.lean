-- Prove2me | solution 1 for N4Code.Y3_implies_dRow2_le_0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:50.940797+00:00
-- url     : https://prove2.me/submissions/addc5366-75ba-489f-8faf-7dafa953213b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hy : Y3 C t y) : dRow C 2 y ≤ dRow C 0 y := by
  have hOle0 : dO C y ≤ dRow C 0 y := by
    unfold dO
    exact min_le_left _ _
  have hdP : dP C y = dO C y := hy.2.2
  rw [← hdP] at hOle0
  simpa [dP, dRow, row2] using hOle0
end N4Code
