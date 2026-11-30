-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:01.323952+00:00
-- url     : https://prove2.me/submissions/461184ab-489e-4c7c-ad62-0ef3426421e8

import Definitions.hex_fa.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W41 = true := by decide +kernel
