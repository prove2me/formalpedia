-- Prove2me | solution 1 for YM246.d4_roots_triangles_and_zero_crossing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:39:30.316533+00:00
-- url     : https://prove2.me/submissions/509657e3-92a9-436c-8cb7-ee4dc8408dbd

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem solution :
    d4Roots.length = 24 ∧
    d4PosRoots.length = 12 ∧
    allL (fun r => intEq (vec4Dot r r) 2 && intEq (vec4Sum r % 2) 0) d4Roots = true ∧
    originTriangles.length = 96 ∧
    countL triCrossesSiteH0 originTriangles = 0 ∧
    countL triCrossesDiag01 originTriangles = 8 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
