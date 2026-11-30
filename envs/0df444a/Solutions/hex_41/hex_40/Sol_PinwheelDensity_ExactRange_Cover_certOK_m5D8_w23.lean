-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:27.945618+00:00
-- url     : https://prove2.me/submissions/f4747be4-c10b-487e-bef9-701e1a2bcc09

import Definitions.hex_d6.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5D8_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W23 = true := by decide +kernel
