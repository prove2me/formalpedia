-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:18:52.102921+00:00
-- url     : https://prove2.me/submissions/90393d79-3e7d-4b55-8f91-c3c1a54b6b4b

import Definitions.hex_58.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m5D8_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W27 = true := by decide +kernel
