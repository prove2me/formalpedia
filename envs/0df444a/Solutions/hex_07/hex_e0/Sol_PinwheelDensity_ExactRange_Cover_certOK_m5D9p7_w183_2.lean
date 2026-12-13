-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w183
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:37.07063+00:00
-- url     : https://prove2.me/submissions/9913691d-b4e5-4438-ae81-7ee5a589975b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_35.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w183
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W183 = true := by
  first | rfl | decide
