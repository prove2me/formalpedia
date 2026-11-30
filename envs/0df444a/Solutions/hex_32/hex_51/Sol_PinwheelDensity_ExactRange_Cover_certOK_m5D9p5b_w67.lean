-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w67
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:25.340508+00:00
-- url     : https://prove2.me/submissions/cc70421d-75a6-4e94-b498-44af9c9f7d1d

import Definitions.hex_2c.hex_36.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w67

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW67 = true := by decide +kernel
