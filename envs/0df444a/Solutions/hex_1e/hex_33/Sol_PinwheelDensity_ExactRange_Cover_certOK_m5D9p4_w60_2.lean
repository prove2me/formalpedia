-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w60
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:42.225121+00:00
-- url     : https://prove2.me/submissions/62a35393-7c95-4fb4-bf39-f1f967808963

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_17.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w60
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W60 = true := by
  first | rfl | decide
