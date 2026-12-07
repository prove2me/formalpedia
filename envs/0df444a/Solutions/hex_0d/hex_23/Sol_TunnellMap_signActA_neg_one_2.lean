-- Prove2me | solution 2 for TunnellMap.signActA_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:10.512933+00:00
-- url     : https://prove2.me/submissions/2d36441a-7be4-49b5-bc0e-de05efbb7694

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
theorem solution {n : ℤ} (hnpos : 0 < n) (y : AResidual n) :
    signActA hnpos (-1) y = negAResidual y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
