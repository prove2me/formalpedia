-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.nontie_neg_large
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:12.885753+00:00
-- url     : https://prove2.me/submissions/c0491f73-b8f5-4fad-a6bc-040772598413

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot (-7) 5 = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
