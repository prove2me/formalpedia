-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w33
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:33.747822+00:00
-- url     : https://prove2.me/submissions/fea5f906-3cd7-4b77-b61a-04943b66e637

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_db.hex_2b.Def_PinwheelDensity_ExactRange_Cert_m4D8_w33
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W33 = true := by
  first | rfl | decide
