-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w78
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:00.895216+00:00
-- url     : https://prove2.me/submissions/bdd40975-3c11-4d1d-b55d-5ce086146307

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_43.hex_1f.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w78
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W78 = true := by
  first | rfl | decide
