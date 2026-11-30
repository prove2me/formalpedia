-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:39.784556+00:00
-- url     : https://prove2.me/submissions/8b066273-ba21-4dd7-9a59-fee15dd6ce99

import Definitions.hex_8b.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m4D9_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W3 = true := by decide +kernel
