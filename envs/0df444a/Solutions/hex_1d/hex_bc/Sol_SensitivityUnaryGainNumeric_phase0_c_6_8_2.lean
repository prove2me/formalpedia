-- Prove2me | solution 2 for SensitivityUnaryGainNumeric.phase0_c_6_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:29:11.386522+00:00
-- url     : https://prove2.me/submissions/49ae01d8-34c1-4bc0-b408-1c8fd4b00ec4

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_75.hex_9f.Def_Sensitivity214439_Phase0_Solutions_UnaryGainFast
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range

namespace SensitivityUnaryGainNumeric
end SensitivityUnaryGainNumeric


/-! Exact unary C(6,8) certificate.  Closed arithmetic is checked by the kernel. -/
open SensitivityUnaryGainNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution :
    warmCheckFast phase0 SensitivityLiteralRay.rayData 6 8
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 6 8) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
