-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w162
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:14.28914+00:00
-- url     : https://prove2.me/submissions/1a630e26-41cd-4b5c-bfab-deb5d190e06c

import Definitions.hex_a3.hex_97.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w162

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W162 = true := by decide +kernel
