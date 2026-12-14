-- Prove2me | solution 3 for SensitivityUnaryWarmGlobalNumeric.phase0_warm_a_10_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:58.690221+00:00
-- url     : https://prove2.me/submissions/3825dc5f-fb91-4a09-8392-0d2e678e55d7

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Definitions.hex_a4.hex_c8.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalData
import Definitions.hex_12.hex_d6.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range

namespace SensitivityUnaryWarmGlobalNumeric
end SensitivityUnaryWarmGlobalNumeric


open SensitivityUnaryWarmGlobalNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 10 11 prices_10_11
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 10 11) = true := by
  first | rfl | decide
