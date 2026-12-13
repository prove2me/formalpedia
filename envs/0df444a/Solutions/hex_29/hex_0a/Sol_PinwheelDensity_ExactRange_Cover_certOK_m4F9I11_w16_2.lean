-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:11.371638+00:00
-- url     : https://prove2.me/submissions/b5ee541d-04de-41a7-a710-d986d60a242a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b8.hex_a5.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w16
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I11W16 = true := by
  first | rfl | decide
