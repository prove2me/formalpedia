-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:24:11.549817+00:00
-- url     : https://prove2.me/submissions/e38d37ee-feff-4934-ac08-428fa6aba896

import Definitions.hex_59.hex_27.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW23 = true := by decide +kernel
