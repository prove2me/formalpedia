-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:36.131591+00:00
-- url     : https://prove2.me/submissions/6d40c964-534b-462a-9a8c-6701e47890d2

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_39.hex_e2.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w16
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I5W16 = true := by
  first | rfl | decide
