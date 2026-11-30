-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w202
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.356269+00:00
-- url     : https://prove2.me/submissions/7e2e84e6-719e-4a8d-ae10-e5f0d95f51da

import Definitions.hex_bb.hex_e6.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w202

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W202 = true := by decide +kernel
