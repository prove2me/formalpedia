-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w29
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:20.139016+00:00
-- url     : https://prove2.me/submissions/f14e5fc0-3ca5-4b17-9369-720b64a1fab9

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d9.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m5D8_w29
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W29 = true := by
  first | rfl | decide
