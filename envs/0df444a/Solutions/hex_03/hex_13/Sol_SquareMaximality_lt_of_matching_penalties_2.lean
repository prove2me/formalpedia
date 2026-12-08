-- Prove2me | solution 2 for SquareMaximality.lt_of_matching_penalties
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:17:19.165641+00:00
-- url     : https://prove2.me/submissions/9fbc8a38-37e0-48c0-8b81-6d6e0a0116a4

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}
theorem solution
    (hab : a - b ≤ -κ * d) (hbc : b - c < κ * d) :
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
