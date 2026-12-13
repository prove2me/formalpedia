-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w22
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:24.239852+00:00
-- url     : https://prove2.me/submissions/f63b4f24-639b-41e3-b976-492aeee81ff5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_2e.hex_42.Def_PinwheelDensity_ExactRange_Cert_m4D9_w22
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W22 = true := by
  first | rfl | decide
