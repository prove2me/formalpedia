-- Prove2me | solution 2 for SquareMaximality.Dual.card_boundedFace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:51:11.273335+00:00
-- url     : https://prove2.me/submissions/7ab481bb-4f10-4550-853d-f2b39233d253

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
theorem solution (r s : ℕ) :
    Fintype.card (BoundedFace r s) = (r - 1) * (s - 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
