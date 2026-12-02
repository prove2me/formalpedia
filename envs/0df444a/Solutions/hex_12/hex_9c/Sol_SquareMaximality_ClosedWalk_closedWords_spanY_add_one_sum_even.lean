-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.closedWords_spanY_add_one_sum_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:40:52.224678+00:00
-- url     : https://prove2.me/submissions/f0566dd0-be95-419a-8a2d-244e260dca08

import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Theorems.hex_21.hex_bc.Thm_SquareMaximality_ClosedWalk_closedWords_spanY_add_one_sum_eq_spanX
import Theorems.hex_61.hex_cf.Thm_SquareMaximality_ClosedWalk_closedWords_spanX_add_one_sum_even


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) :
    ∑ ω ∈ closedWords (2 * a), (spanY ω + 1) =
      Nat.choose (2 * (2 * a)) (2 * a) := by
  rw [closedWords_spanY_add_one_sum_eq_spanX,
    closedWords_spanX_add_one_sum_even]
end SquareMaximality.ClosedWalk
