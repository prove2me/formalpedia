-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.062465+00:00
-- url     : https://prove2.me/submissions/de630bd1-e163-4013-b2ab-dabe5e8688dc

import Definitions.hex_be.hex_49.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W39 = true := by decide +kernel
