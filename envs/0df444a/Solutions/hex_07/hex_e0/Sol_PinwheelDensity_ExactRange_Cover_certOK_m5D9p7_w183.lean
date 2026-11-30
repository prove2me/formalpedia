-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w183
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:24.651186+00:00
-- url     : https://prove2.me/submissions/618b7d07-7e0c-4136-8b72-3261963265dd

import Definitions.hex_35.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w183

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W183 = true := by decide +kernel
