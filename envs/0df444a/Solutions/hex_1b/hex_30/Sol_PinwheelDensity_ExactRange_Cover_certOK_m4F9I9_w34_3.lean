-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w34
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:50.440321+00:00
-- url     : https://prove2.me/submissions/24e69f3c-ccfc-407f-aa8c-1147eb0c9005

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d1.hex_28.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w34
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I9W34 = true := by
  first | rfl | decide
