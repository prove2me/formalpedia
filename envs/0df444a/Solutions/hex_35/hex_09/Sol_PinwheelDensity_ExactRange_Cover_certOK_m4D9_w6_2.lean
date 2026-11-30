-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:15.204338+00:00
-- url     : https://prove2.me/submissions/ba917001-cc3d-44da-8ddb-17dd81d4edaf

import Definitions.hex_0c.hex_13.Def_PinwheelDensity_ExactRange_Cert_m4D9_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W6 = true := by decide +kernel
