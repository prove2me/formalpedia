-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w56
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:23.864666+00:00
-- url     : https://prove2.me/submissions/1305d372-e7cb-4a6c-8ae3-99d596c9ab85

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_13.hex_4f.Def_PinwheelDensity_ExactRange_Cert_m4D9_w56
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W56 = true := by
  first | rfl | decide
