-- Prove2me | solution 2 for YM247.d4_triangles_per_edge_and_degree
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:45.263722+00:00
-- url     : https://prove2.me/submissions/ddcd2587-0988-493f-9358-fa26cc9aea24

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution :
    myAll (fun r => Nat.beq (myLength (myFilter (fun s => intEq (dot4 r s) 1) d4Roots)) 8) d4Roots = true ∧
    3 * (8 - 1) = 21 ∧ 4 * (6 - 1) = 20 := by
  decide +kernel
