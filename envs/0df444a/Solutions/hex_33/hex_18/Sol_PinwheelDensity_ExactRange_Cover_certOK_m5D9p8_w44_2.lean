-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w44
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:24.20033+00:00
-- url     : https://prove2.me/submissions/c5378e08-a25d-4c4d-aedf-eb0d2ea9acf8

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_43.hex_9b.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w44
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W44 = true := by
  first | rfl | decide
