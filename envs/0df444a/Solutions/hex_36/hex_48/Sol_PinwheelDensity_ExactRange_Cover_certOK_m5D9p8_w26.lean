-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:44.475573+00:00
-- url     : https://prove2.me/submissions/99a42f30-b62a-4b32-93d1-0aff4b28b0fc

import Definitions.hex_94.hex_ae.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W26 = true := by decide +kernel
