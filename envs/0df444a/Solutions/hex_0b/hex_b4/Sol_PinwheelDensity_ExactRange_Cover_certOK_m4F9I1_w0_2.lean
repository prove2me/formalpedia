-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I1_w0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:44.084339+00:00
-- url     : https://prove2.me/submissions/ae21a265-b0e1-4f19-b698-45b9b0274cf4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_15.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w0
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I1W0 = true := by
  first | rfl | decide
