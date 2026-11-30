-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:12:14.479987+00:00
-- url     : https://prove2.me/submissions/922ac1a3-6fe7-4c58-acf6-5a6e3b33af92

import Definitions.hex_c6.hex_be.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W50 = true := by decide +kernel
