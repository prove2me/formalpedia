-- Prove2me | solution 1 for SquareMaximality.rectangle_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:01:45.210023+00:00
-- url     : https://prove2.me/submissions/d206e6a0-3576-4573-a010-f09741cab32e

import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Theorems.hex_38.hex_1d.Thm_SquareMaximality_standardRectangle_connected

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
theorem _root_.solution (a b : ℤ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (inducedGrid (rectangle a b r s)).Connected :=
  (rectangleTranslationIso a b r s).connected_iff.mp
    (standardRectangle_connected hr hs)
end SquareMaximality
