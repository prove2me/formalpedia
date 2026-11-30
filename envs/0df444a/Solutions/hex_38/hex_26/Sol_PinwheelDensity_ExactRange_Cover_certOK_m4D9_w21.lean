-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:19:39.428281+00:00
-- url     : https://prove2.me/submissions/c5e5f31d-c35c-4a10-acdc-30de782766b7

import Definitions.hex_6e.hex_4c.Def_PinwheelDensity_ExactRange_Cert_m4D9_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W21 = true := by decide +kernel
