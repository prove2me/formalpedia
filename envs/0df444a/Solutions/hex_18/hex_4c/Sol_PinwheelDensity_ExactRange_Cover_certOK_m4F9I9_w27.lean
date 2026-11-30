-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:25:39.901136+00:00
-- url     : https://prove2.me/submissions/8121c3b5-bf75-461a-be6b-122c530cefe3

import Definitions.hex_58.hex_5c.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W27 = true := by decide +kernel
