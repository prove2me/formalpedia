-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.187054+00:00
-- url     : https://prove2.me/submissions/74c0fd58-7686-4588-962a-3383969adf82

import Definitions.hex_43.hex_9b.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W44 = true := by decide +kernel
