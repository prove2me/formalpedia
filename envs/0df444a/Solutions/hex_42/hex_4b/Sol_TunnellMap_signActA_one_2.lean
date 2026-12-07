-- Prove2me | solution 2 for TunnellMap.signActA_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:38.448014+00:00
-- url     : https://prove2.me/submissions/ef437f9d-2a06-4419-8a5f-209548a44ded

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
theorem solution {n : ℤ} (hnpos : 0 < n) (y : AResidual n) :
    signActA hnpos 1 y = y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
