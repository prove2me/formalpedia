-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:58:33.107741+00:00
-- url     : https://prove2.me/submissions/2c97b207-93aa-467c-b4c8-2a4f2762bafc

import Definitions.hex_be.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m4D8_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W18 = true := by decide +kernel
