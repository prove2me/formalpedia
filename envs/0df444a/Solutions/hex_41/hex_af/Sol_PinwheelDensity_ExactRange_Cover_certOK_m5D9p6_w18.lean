-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:11.647903+00:00
-- url     : https://prove2.me/submissions/6cb396cb-7da9-4324-8a53-8d8a115c3cf7

import Definitions.hex_ee.hex_fd.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W18 = true := by decide +kernel
