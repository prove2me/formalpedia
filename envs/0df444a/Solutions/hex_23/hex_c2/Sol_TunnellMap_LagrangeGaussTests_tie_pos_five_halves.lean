-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.tie_pos_five_halves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:56:40.094615+00:00
-- url     : https://prove2.me/submissions/427a8279-763c-4186-a2c4-5ebbfa3a43ff

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot 10 4 = 2 := by decide
end TunnellMap.LagrangeGaussTests
