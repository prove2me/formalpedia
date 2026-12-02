-- Prove2me | solution 1 for SquareMaximality.Dual.squareScanCurrent_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:20:20.090714+00:00
-- url     : https://prove2.me/submissions/7d612dbd-8247-4507-b017-7f51bf015211

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) (d : SquareScanShift n X Y) :
    squareGridCoord n (squareScanCurrent z hx hy hX hY d) =
      (z.1 + 1 + d.1.1, z.2 + d.2.1) :=
  rfl
end SquareMaximality.Dual
