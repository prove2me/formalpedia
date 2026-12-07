-- Prove2me | solution 2 for Newton.killingForm_via_ad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:51:27.107431+00:00
-- url     : https://prove2.me/submissions/040b3df0-e652-49d2-bc94-0b64a63ecf67

import Definitions.hex_5b.hex_3c.Def_Newton_Gauge_LieAlgebra
import Definitions.hex_f2.hex_7d.Def_Newton_Gauge_StructureConstants
set_option autoImplicit false
open Matrix
open Newton
variable {N : ℕ}
theorem solution [DecidableEq (Fin N)] (A B : SuNAlgebra N) :
    killingForm A B = trace (A.matrix * B.matrix) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
