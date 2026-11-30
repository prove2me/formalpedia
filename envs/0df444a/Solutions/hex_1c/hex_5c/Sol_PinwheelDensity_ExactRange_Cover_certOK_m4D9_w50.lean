-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:24.366276+00:00
-- url     : https://prove2.me/submissions/8e3de1a1-5651-4149-b654-c29ed0f84671

import Definitions.hex_94.hex_34.Def_PinwheelDensity_ExactRange_Cert_m4D9_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W50 = true := by decide +kernel
