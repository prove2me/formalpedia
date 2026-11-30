-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:43.796936+00:00
-- url     : https://prove2.me/submissions/d12d7ee3-9803-4736-8819-183971c49bd0

import Definitions.hex_52.hex_ca.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W8 = true := by decide +kernel
