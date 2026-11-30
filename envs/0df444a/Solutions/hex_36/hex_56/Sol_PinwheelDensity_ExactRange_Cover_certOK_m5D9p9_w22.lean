-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:02:01.676552+00:00
-- url     : https://prove2.me/submissions/7d01e0aa-a7f8-405c-933e-7e57a7d08727

import Definitions.hex_d5.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W22 = true := by decide +kernel
