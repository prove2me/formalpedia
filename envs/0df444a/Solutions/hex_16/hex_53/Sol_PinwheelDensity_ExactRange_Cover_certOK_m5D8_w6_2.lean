-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:13.024812+00:00
-- url     : https://prove2.me/submissions/236c67d6-fbdc-4385-a896-2b167db230ab

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_49.hex_c0.Def_PinwheelDensity_ExactRange_Cert_m5D8_w6
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W6 = true := by
  first | rfl | decide
