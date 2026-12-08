-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.tie_pos_five_halves
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:46.094581+00:00
-- url     : https://prove2.me/submissions/5d1bf7b0-103b-4d28-852c-aeccf877e570

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot 10 4 = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
