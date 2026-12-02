-- Prove2me | solution 1 for SquareMaximality.tau_pos_iff_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:45.701423+00:00
-- url     : https://prove2.me/submissions/f2189dd5-cc0c-4d57-b38d-d6e8131d6516

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Theorems.hex_e3.hex_f6.Thm_SquareMaximality_treeCount_pos_iff_connected

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution (S : Finset Point) :
    0 < tau S ↔ (inducedGrid S).Connected :=
  treeCount_pos_iff_connected (inducedGrid S)
end SquareMaximality
