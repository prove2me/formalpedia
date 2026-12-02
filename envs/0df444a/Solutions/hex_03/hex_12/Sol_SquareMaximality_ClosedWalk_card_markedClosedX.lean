-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.card_markedClosedX
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:38:09.579151+00:00
-- url     : https://prove2.me/submissions/e5426afa-e73f-4911-b0c2-696033c738f8

import Definitions.hex_de.hex_90.Def_SquareMaximality_ClosedWalk_VerticalCount
import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
import Theorems.hex_c1.hex_8b.Thm_SquareMaximality_ClosedWalk_card_verticalZero


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) :
    Fintype.card (MarkedClosedX a) = Nat.choose (2 * (2 * a)) (2 * a) := by
  rw [Fintype.card_congr (markedClosedXEquivVerticalZero a), card_verticalZero]
end SquareMaximality.ClosedWalk
