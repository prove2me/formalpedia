-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:45.262292+00:00
-- url     : https://prove2.me/submissions/f0349789-bdb4-4175-8aab-48b2f8955047

import Definitions.hex_f3.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W35 = true := by decide +kernel
