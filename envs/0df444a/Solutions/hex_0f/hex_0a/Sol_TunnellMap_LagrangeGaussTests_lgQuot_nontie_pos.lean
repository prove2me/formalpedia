-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.lgQuot_nontie_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:04:35.812242+00:00
-- url     : https://prove2.me/submissions/bf181c0e-6fb2-428a-a49b-17416b7332ad

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : lgQuot ⟨1, 2, 0⟩ ⟨1, 1, 0⟩ = 1 := by decide
end TunnellMap.LagrangeGaussTests
