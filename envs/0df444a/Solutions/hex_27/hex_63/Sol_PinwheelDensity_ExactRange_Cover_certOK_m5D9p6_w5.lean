-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:22:08.022376+00:00
-- url     : https://prove2.me/submissions/5d615e7d-d926-4d53-9be9-7df3428684d7

import Definitions.hex_93.hex_e1.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W5 = true := by decide +kernel
