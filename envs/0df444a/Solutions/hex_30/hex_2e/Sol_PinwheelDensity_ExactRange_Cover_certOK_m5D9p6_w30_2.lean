-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w30
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:07.388807+00:00
-- url     : https://prove2.me/submissions/0c775451-f3c3-4639-95af-614ebf20f1fd

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_a1.hex_94.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w30
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W30 = true := by
  first | rfl | decide
