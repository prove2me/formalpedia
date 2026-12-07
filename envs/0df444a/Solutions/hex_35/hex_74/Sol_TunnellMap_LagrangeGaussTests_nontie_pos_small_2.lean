-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.nontie_pos_small
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:43.733673+00:00
-- url     : https://prove2.me/submissions/a2387a2d-9616-4296-b479-5999d555f2fc

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot 3 5 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
