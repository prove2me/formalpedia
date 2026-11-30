-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w165
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.720614+00:00
-- url     : https://prove2.me/submissions/36b78693-4489-4e00-9b7b-94ef51b8c0dc

import Definitions.hex_cc.hex_4f.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w165

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW165 = true := by decide +kernel
