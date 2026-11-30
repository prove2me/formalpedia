-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:47.391135+00:00
-- url     : https://prove2.me/submissions/2dfe479e-96b5-42cf-8351-8650dce1bf1e

import Definitions.hex_e6.hex_21.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W50 = true := by decide +kernel
