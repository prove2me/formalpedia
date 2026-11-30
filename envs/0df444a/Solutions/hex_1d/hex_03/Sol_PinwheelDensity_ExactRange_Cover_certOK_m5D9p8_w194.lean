-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w194
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:14.81546+00:00
-- url     : https://prove2.me/submissions/c761997a-a209-4e12-88f0-d671216c2c38

import Definitions.hex_23.hex_fc.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w194

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W194 = true := by decide +kernel
