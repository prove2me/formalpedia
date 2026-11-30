-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w145
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.243171+00:00
-- url     : https://prove2.me/submissions/49e5b6eb-846b-4365-9af0-bd09bb330ee9

import Definitions.hex_60.hex_cb.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w145

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW145 = true := by decide +kernel
