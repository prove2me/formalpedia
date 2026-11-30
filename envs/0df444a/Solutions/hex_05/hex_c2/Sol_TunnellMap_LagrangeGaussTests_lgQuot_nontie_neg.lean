-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.lgQuot_nontie_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:06:11.722383+00:00
-- url     : https://prove2.me/submissions/76a36c69-ef44-4e0d-9d8f-7b79c76494f6

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : lgQuot ⟨1, 2, 0⟩ ⟨-1, -1, 0⟩ = -1 := by decide
end TunnellMap.LagrangeGaussTests
