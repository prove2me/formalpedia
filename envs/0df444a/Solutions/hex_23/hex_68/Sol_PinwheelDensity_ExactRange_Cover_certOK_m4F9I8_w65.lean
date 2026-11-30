-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w65
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:29.032126+00:00
-- url     : https://prove2.me/submissions/7c2602e1-edb9-48c7-a6a0-c5670bafaaf1

import Definitions.hex_86.hex_48.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w65

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W65 = true := by decide +kernel
