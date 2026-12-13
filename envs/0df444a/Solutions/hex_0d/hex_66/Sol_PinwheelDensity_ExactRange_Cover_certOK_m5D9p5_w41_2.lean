-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:52.533727+00:00
-- url     : https://prove2.me/submissions/bbd71ae7-6871-4a02-bc8d-6f9638fdb476

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_fe.hex_51.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w41
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5W41 = true := by
  first | rfl | decide
