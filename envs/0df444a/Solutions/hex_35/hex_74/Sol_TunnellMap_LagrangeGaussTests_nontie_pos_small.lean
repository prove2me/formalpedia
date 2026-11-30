-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.nontie_pos_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:57:35.127809+00:00
-- url     : https://prove2.me/submissions/6d77414b-3b62-4317-9ada-c2287c85c55c

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot 3 5 = 1 := by decide
end TunnellMap.LagrangeGaussTests
