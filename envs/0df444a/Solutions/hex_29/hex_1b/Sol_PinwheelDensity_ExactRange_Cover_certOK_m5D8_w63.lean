-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w63
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:50:20.393838+00:00
-- url     : https://prove2.me/submissions/eeff69a9-adc9-4c06-a577-532178c881cd

import Definitions.hex_99.hex_32.Def_PinwheelDensity_ExactRange_Cert_m5D8_w63

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W63 = true := by decide +kernel
