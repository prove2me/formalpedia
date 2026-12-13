-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:25.833588+00:00
-- url     : https://prove2.me/submissions/606f52be-1612-4a94-a518-53080333da98

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_39.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w41
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I3bW41 = true := by
  first | rfl | decide
