-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w75
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:14:59.486905+00:00
-- url     : https://prove2.me/submissions/ce9f4b2a-fc95-43ae-a2cd-f563d267eac3

import Definitions.hex_67.hex_95.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w75

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W75 = true := by decide +kernel
