-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:25.193311+00:00
-- url     : https://prove2.me/submissions/9a1e8171-23c6-4e8e-b7cd-0bba854043dd

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d2.hex_7f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w15
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I3bW15 = true := by
  first | rfl | decide
