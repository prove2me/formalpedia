-- Prove2me | solution 2 for TunnellMap.FreeInvolution.signAct_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:16.657838+00:00
-- url     : https://prove2.me/submissions/27124ba3-5658-40ee-adc8-c006338dd1bb

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
open TunnellMap.FreeInvolution
variable {X : Type*} (I : FreeInvolution X)
theorem solution (x : X) : I.signAct 1 x = x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
