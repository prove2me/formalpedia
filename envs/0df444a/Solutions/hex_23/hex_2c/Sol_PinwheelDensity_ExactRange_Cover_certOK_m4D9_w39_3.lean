-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w39
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:24.821791+00:00
-- url     : https://prove2.me/submissions/a2b58eaf-428d-4c33-966c-fe96e6b74c55

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_31.hex_45.Def_PinwheelDensity_ExactRange_Cert_m4D9_w39
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W39 = true := by
  first | rfl | decide
