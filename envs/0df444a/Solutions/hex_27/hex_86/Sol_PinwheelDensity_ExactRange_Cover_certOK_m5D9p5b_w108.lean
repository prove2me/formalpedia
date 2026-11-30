-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w108
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:23:45.941711+00:00
-- url     : https://prove2.me/submissions/bdab8d0e-86ee-4e85-a7ef-6baee136281e

import Definitions.hex_cf.hex_f5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w108

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW108 = true := by decide +kernel
