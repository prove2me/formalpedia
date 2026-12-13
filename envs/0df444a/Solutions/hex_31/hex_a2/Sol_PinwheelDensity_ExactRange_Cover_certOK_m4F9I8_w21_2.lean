-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:44.154352+00:00
-- url     : https://prove2.me/submissions/9aae3b08-c546-4559-8522-e642ef27e4a4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_27.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w21
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I8W21 = true := by
  first | rfl | decide
