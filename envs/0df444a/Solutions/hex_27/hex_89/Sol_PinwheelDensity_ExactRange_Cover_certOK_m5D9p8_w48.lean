-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:39.263634+00:00
-- url     : https://prove2.me/submissions/8bc65dc6-fcb9-4513-9807-6bc078988cc5

import Definitions.hex_4c.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w48

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W48 = true := by decide +kernel
