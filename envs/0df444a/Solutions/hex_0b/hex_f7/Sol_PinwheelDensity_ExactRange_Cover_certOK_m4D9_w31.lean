-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:17:59.840122+00:00
-- url     : https://prove2.me/submissions/3e3020d8-f9d7-4282-bd08-146bfac805e5

import Definitions.hex_13.hex_cf.Def_PinwheelDensity_ExactRange_Cert_m4D9_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W31 = true := by decide +kernel
