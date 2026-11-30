-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w167
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.584848+00:00
-- url     : https://prove2.me/submissions/60196d69-9e90-4331-8034-bb2654ab0191

import Definitions.hex_77.hex_2f.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w167

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W167 = true := by decide +kernel
