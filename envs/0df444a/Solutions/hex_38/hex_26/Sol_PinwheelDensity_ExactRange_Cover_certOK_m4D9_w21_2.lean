-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:31.955484+00:00
-- url     : https://prove2.me/submissions/2072f2b4-ce19-4c69-9fd1-07e3b8eea5c7

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_6e.hex_4c.Def_PinwheelDensity_ExactRange_Cert_m4D9_w21
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W21 = true := by
  first | rfl | decide
