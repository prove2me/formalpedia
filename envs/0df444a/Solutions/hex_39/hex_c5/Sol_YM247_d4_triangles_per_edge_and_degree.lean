-- Prove2me | solution 1 for YM247.d4_triangles_per_edge_and_degree
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:21:37.690421+00:00
-- url     : https://prove2.me/submissions/21a00dda-c547-42f2-b70b-deb43c258d77

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution :
    myAll (fun r => Nat.beq (myLength (myFilter (fun s => intEq (dot4 r s) 1) d4Roots)) 8) d4Roots = true ∧
    3 * (8 - 1) = 21 ∧ 4 * (6 - 1) = 20 :=
  ⟨rfl, rfl, rfl⟩
