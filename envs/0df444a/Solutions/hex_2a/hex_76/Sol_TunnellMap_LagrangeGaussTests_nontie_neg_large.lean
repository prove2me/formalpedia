-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.nontie_neg_large
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:04:09.248053+00:00
-- url     : https://prove2.me/submissions/4d74ef04-dd3b-444b-abc3-1a72eccb87ef

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot (-7) 5 = -1 := by decide
end TunnellMap.LagrangeGaussTests
