-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w47
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:33.823669+00:00
-- url     : https://prove2.me/submissions/f7cdb351-d190-45d2-b8fc-b2e0f66e7909

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_a1.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m4D8_w47
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W47 = true := by
  first | rfl | decide
