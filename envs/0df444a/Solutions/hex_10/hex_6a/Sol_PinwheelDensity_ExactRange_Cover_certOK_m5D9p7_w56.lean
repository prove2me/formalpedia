-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w56
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:57.209798+00:00
-- url     : https://prove2.me/submissions/fef1b595-1f1f-4c82-a9b2-3307ede553b1

import Definitions.hex_6b.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w56

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W56 = true := by decide +kernel
