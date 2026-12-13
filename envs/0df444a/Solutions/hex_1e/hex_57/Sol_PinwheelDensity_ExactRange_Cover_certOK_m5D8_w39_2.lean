-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w39
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:16.528484+00:00
-- url     : https://prove2.me/submissions/accd94ff-e565-4711-963c-ae578db5598f

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_a8.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m5D8_w39
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W39 = true := by
  first | rfl | decide
