-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:35.761253+00:00
-- url     : https://prove2.me/submissions/c7f2bc09-e91a-4936-89f6-7ab7fe7177f5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b3.hex_29.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w20
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I6W20 = true := by
  first | rfl | decide
