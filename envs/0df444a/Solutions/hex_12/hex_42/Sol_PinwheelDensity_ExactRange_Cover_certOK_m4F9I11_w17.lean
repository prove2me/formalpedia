-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:04.430259+00:00
-- url     : https://prove2.me/submissions/a91727eb-fdc4-4b0e-a5b4-75b9b6cc81ba

import Definitions.hex_24.hex_14.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W17 = true := by decide +kernel
