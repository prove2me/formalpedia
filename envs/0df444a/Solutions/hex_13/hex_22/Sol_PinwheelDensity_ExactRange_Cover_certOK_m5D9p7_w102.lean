-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w102
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:57.040305+00:00
-- url     : https://prove2.me/submissions/3724ca0a-22fb-4796-b10b-da0059e5d5c0

import Definitions.hex_ed.hex_e1.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w102

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W102 = true := by decide +kernel
