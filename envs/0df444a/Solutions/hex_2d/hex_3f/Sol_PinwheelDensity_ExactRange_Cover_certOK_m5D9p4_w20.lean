-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:22.289489+00:00
-- url     : https://prove2.me/submissions/316856da-db20-4bb3-8e1e-5ce0cedb25a3

import Definitions.hex_fa.hex_64.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W20 = true := by decide +kernel
