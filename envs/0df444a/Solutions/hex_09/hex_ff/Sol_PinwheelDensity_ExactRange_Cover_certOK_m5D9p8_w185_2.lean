-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w185
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:15.591707+00:00
-- url     : https://prove2.me/submissions/13513f25-58f7-4261-9854-287228f97b60

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_26.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w185
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W185 = true := by
  first | rfl | decide
