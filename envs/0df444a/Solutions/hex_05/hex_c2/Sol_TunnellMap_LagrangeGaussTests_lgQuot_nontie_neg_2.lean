-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.lgQuot_nontie_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:12:06.958667+00:00
-- url     : https://prove2.me/submissions/1b3a1c8f-3ad8-4516-b81c-7575c35f28a2

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : lgQuot ⟨1, 2, 0⟩ ⟨-1, -1, 0⟩ = -1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
