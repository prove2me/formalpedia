-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w60
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.33425+00:00
-- url     : https://prove2.me/submissions/1e410997-a4a9-4394-a261-196f5e073ee3

import Definitions.hex_0f.hex_e2.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w60

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW60 = true := by decide +kernel
