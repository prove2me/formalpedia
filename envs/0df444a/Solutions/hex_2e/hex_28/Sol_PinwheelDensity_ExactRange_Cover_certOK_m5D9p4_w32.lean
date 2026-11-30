-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:22.280688+00:00
-- url     : https://prove2.me/submissions/c30f948b-8fcf-48d2-98da-fd8090b234ad

import Definitions.hex_e1.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W32 = true := by decide +kernel
