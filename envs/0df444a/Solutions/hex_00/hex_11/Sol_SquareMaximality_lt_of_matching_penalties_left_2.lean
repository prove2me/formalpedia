-- Prove2me | solution 2 for SquareMaximality.lt_of_matching_penalties_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:17:19.091579+00:00
-- url     : https://prove2.me/submissions/c0ee4ee2-ef50-4f0c-b6cb-93e4cb9b0136

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}
theorem solution
    (hab : a - b < -κ * d) (hbc : b - c ≤ κ * d) :
    a < c := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
