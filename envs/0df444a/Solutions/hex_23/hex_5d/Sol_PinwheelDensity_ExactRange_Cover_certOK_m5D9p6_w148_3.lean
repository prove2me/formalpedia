-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w148
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:25.276944+00:00
-- url     : https://prove2.me/submissions/705ac707-b98d-4902-b31d-010a46ce9f3c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_63.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w148
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W148 = true := by
  first | rfl | decide
