-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w122
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:38.192921+00:00
-- url     : https://prove2.me/submissions/96919d4a-9b42-4b8c-bde6-f38265da7b50

import Definitions.hex_91.hex_f6.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w122

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW122 = true := by decide +kernel
