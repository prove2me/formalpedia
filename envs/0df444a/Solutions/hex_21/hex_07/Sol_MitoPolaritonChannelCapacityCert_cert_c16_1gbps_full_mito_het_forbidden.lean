-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.cert_c16_1gbps_full_mito_het_forbidden
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:14:38.561066+00:00
-- url     : https://prove2.me/submissions/8c386831-120f-4ac1-bac3-44b9ed983b0b

import Mathlib.Tactic.NormNum

theorem solution :
    326 * 100 < 32609 := by
  norm_num
