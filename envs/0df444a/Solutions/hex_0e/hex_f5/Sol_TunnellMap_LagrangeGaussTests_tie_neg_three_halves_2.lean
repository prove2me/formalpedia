-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.tie_neg_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:12.936979+00:00
-- url     : https://prove2.me/submissions/701a034b-ea8f-4d7f-b630-4daa34999500

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot (-3) 2 = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
