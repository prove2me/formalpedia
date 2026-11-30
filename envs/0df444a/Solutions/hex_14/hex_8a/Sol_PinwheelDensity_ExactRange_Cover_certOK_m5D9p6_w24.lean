-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:22:07.998936+00:00
-- url     : https://prove2.me/submissions/58a3ed31-4a50-4c3b-8794-d7a352454657

import Definitions.hex_97.hex_75.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W24 = true := by decide +kernel
