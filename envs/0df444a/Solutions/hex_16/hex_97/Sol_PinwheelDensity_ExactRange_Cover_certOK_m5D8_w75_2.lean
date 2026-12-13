-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w75
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:16.339217+00:00
-- url     : https://prove2.me/submissions/c79b0a99-41f2-4a19-ac6b-7a0bde831dc8

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_24.hex_3b.Def_PinwheelDensity_ExactRange_Cert_m5D8_w75
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W75 = true := by
  first | rfl | decide
