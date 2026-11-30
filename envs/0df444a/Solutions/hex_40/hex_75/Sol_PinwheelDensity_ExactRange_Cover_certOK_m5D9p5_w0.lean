-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:39:09.686982+00:00
-- url     : https://prove2.me/submissions/412c77df-a4ff-4622-9c66-62643186f1e4

import Definitions.hex_f3.hex_d9.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W0 = true := by decide +kernel
