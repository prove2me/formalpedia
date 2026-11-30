-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:13.898258+00:00
-- url     : https://prove2.me/submissions/9b37eb20-c779-4efc-81f7-e99ee016109f

import Definitions.hex_4f.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W44 = true := by decide +kernel
