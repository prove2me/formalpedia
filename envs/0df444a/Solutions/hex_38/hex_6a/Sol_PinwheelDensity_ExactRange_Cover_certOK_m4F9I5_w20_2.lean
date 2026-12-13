-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:36.19359+00:00
-- url     : https://prove2.me/submissions/03e6edbf-3b9f-4f5f-a819-95750f683c16

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_27.hex_07.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w20
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I5W20 = true := by
  first | rfl | decide
