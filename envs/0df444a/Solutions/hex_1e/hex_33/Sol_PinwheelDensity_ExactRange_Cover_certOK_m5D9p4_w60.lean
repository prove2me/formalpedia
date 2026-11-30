-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w60
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:32:06.505826+00:00
-- url     : https://prove2.me/submissions/67fcfa03-14f0-4798-8d99-2424af0cb03d

import Definitions.hex_17.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w60

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W60 = true := by decide +kernel
