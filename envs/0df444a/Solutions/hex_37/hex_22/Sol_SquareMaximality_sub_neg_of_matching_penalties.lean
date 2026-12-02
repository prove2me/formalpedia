-- Prove2me | solution 1 for SquareMaximality.sub_neg_of_matching_penalties
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:35.005127+00:00
-- url     : https://prove2.me/submissions/4da9b246-1cac-42f6-884b-6299675e2ba0

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}
namespace SquareMaximality
theorem _root_.solution
    (hab : a - b ≤ -κ * d) (hbc : b - c < κ * d) :
    a - c < 0 := by
  linarith
end SquareMaximality
