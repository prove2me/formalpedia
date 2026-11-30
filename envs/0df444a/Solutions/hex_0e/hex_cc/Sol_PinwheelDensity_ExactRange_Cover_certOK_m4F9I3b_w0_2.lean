-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:06.695155+00:00
-- url     : https://prove2.me/submissions/b255af7c-68be-4c9c-b786-de6c05d601ab

import Definitions.hex_6c.hex_52.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW0 = true := by decide +kernel
