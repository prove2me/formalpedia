-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w52
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:36:16.081012+00:00
-- url     : https://prove2.me/submissions/abc29bba-a7b7-48c0-a984-ffe2c30f7ef4

import Definitions.hex_40.hex_61.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w52

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W52 = true := by decide +kernel
