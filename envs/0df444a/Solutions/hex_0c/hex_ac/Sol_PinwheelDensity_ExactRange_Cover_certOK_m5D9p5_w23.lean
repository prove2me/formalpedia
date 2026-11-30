-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:43:46.594153+00:00
-- url     : https://prove2.me/submissions/169f9ef3-7467-4f3e-a131-e568ba3ab55a

import Definitions.hex_ac.hex_06.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W23 = true := by decide +kernel
