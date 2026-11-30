-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:07.216099+00:00
-- url     : https://prove2.me/submissions/9d4cbad2-fcd2-416e-a068-611d536a1c14

import Definitions.hex_c5.hex_9e.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W14 = true := by decide +kernel
