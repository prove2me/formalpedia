-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:27.971499+00:00
-- url     : https://prove2.me/submissions/8f6d4094-d9fc-41b6-8f26-69ee9f36e3fa

import Definitions.hex_59.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W33 = true := by decide +kernel
