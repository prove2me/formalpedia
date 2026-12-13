-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w17
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:53.406612+00:00
-- url     : https://prove2.me/submissions/33e3cef0-0b6a-4c38-9544-0a6e1e3ae9bc

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e9.hex_62.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w17
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W17 = true := by
  first | rfl | decide
