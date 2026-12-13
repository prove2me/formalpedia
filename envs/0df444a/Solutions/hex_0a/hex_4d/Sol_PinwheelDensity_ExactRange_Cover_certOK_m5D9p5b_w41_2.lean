-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:44.115348+00:00
-- url     : https://prove2.me/submissions/7bbe0765-8ed6-4db4-8371-501497d0f28e

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_a0.hex_94.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w41
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW41 = true := by
  first | rfl | decide
