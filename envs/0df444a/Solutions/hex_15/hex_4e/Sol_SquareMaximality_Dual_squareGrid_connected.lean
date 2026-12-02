-- Prove2me | solution 1 for SquareMaximality.Dual.squareGrid_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:26:55.791165+00:00
-- url     : https://prove2.me/submissions/b7fedc5d-a3f0-4ac6-8ed8-d695229cb6a8

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Theorems.hex_a0.hex_10.Thm_SquareMaximality_Dual_rectanglePrimal_connected


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution {n : ℕ} (hn : 0 < n) :
    (squareGrid n).Connected := by
  change (rectanglePrimal n n).toSimpleGraph.Connected
  exact rectanglePrimal_connected hn hn
end SquareMaximality.Dual
