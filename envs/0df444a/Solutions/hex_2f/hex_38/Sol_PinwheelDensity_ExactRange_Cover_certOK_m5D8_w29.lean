-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:56:48.58036+00:00
-- url     : https://prove2.me/submissions/c15a7cad-e8fc-44ee-89dc-d9b6fd64fdd2

import Definitions.hex_d9.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m5D8_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W29 = true := by decide +kernel
