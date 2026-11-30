-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:44:26.101215+00:00
-- url     : https://prove2.me/submissions/a331c307-70e7-4627-af0d-6634ee7dede2

import Definitions.hex_87.hex_20.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW27 = true := by decide +kernel
