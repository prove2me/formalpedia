-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w95
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.670751+00:00
-- url     : https://prove2.me/submissions/129698fa-868d-4c52-9aa4-f2bc245d0906

import Definitions.hex_fa.hex_53.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w95

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW95 = true := by decide +kernel
