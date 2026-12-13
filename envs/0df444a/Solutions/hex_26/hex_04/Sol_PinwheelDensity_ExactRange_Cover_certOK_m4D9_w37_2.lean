-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w37
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:22.322286+00:00
-- url     : https://prove2.me/submissions/40b776ab-4f30-4eb9-8854-c04fdea56832

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_6c.hex_63.Def_PinwheelDensity_ExactRange_Cert_m4D9_w37
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W37 = true := by
  first | rfl | decide
