-- Prove2me | solution 1 for SquareMaximality.Dual.rectangleDual_not_isLoop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:35:42.599182+00:00
-- url     : https://prove2.me/submissions/6402b61c-a4c2-4a67-ad3b-b843d17883fe

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Theorems.hex_9f.hex_8c.Thm_SquareMaximality_Dual_horizontalBelow_ne_horizontalAbove
import Theorems.hex_3d.hex_dd.Thm_SquareMaximality_Dual_verticalLeft_ne_verticalRight
import Theorems.hex_0f.hex_89.Thm_SquareMaximality_Multigraph_LabeledMultigraph_not_isLoop_of_isLink_of_ne


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (e : RectangleEdge r s) :
    ¬(rectangleDual r s).IsLoop e := by
  cases e with
  | horizontal e =>
      apply (rectangleDual r s).not_isLoop_of_isLink_of_ne
        (u := horizontalBelow e) (v := horizontalAbove e)
      · rfl
      · exact horizontalBelow_ne_horizontalAbove hs e
  | vertical e =>
      apply (rectangleDual r s).not_isLoop_of_isLink_of_ne
        (u := verticalLeft e) (v := verticalRight e)
      · rfl
      · exact verticalLeft_ne_verticalRight hr e
end SquareMaximality.Dual
