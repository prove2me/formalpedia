-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w36
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:35.204594+00:00
-- url     : https://prove2.me/submissions/2e6d75f3-cb14-4604-a5de-3363a3deffde

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_83.hex_c6.Def_PinwheelDensity_ExactRange_Cert_m4D8_w36
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W36 = true := by
  first | rfl | decide
