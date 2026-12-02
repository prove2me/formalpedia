-- Prove2me | solution 1 for SquareMaximality.lt_of_matching_penalties_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:35.379321+00:00
-- url     : https://prove2.me/submissions/f279d225-f243-41c7-9562-0f7a9a93ba42

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}
namespace SquareMaximality
theorem _root_.solution
    (hab : a - b < -κ * d) (hbc : b - c ≤ κ * d) :
    a < c := by
  linarith
end SquareMaximality
