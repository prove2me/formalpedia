-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:24.754392+00:00
-- url     : https://prove2.me/submissions/6c44b2b9-ef22-4f46-8220-87afd35ff439

import Definitions.hex_db.hex_2b.Def_PinwheelDensity_ExactRange_Cert_m4D8_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W33 = true := by decide +kernel
