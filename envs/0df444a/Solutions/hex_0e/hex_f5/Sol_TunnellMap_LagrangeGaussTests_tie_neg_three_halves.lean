-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.tie_neg_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:55:43.915448+00:00
-- url     : https://prove2.me/submissions/b45a1ca4-600d-4e31-bec3-1bc3769ee644

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot (-3) 2 = -1 := by decide
end TunnellMap.LagrangeGaussTests
