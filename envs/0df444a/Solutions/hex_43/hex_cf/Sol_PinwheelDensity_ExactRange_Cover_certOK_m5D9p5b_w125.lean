-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w125
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.152135+00:00
-- url     : https://prove2.me/submissions/5eec7c1c-4940-4b37-9c00-f18ca0f412bc

import Definitions.hex_ac.hex_ca.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w125

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW125 = true := by decide +kernel
