-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w136
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.209475+00:00
-- url     : https://prove2.me/submissions/4bb3a444-656c-451a-b56f-c8e9522b36e7

import Definitions.hex_85.hex_99.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w136

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W136 = true := by decide +kernel
