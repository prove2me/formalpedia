-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w52
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:27.999027+00:00
-- url     : https://prove2.me/submissions/c5acbdcf-9e72-4d9d-8582-d90d6e29b89a

import Definitions.hex_08.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D8_w52

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W52 = true := by decide +kernel
