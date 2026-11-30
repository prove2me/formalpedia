-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:38.92338+00:00
-- url     : https://prove2.me/submissions/54323875-6496-42d0-aedb-602ba608c135

import Definitions.hex_27.hex_07.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W20 = true := by decide +kernel
