-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w121
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:53.180322+00:00
-- url     : https://prove2.me/submissions/cdc2c2f8-92bb-40a5-a3d4-edf220516e41

import Definitions.hex_5d.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w121

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W121 = true := by decide +kernel
