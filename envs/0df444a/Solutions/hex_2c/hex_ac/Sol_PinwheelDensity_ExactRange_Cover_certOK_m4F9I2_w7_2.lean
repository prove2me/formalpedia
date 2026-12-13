-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:43.331778+00:00
-- url     : https://prove2.me/submissions/95a95865-0d83-49ca-a2f4-ec7ebbdcbf28

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_bb.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w7
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I2W7 = true := by
  first | rfl | decide
