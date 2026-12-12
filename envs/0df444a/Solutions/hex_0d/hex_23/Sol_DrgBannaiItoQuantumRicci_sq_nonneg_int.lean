-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:57:19.401989+00:00
-- url     : https://prove2.me/submissions/1db98e36-ea2f-49d8-bcdb-1c683643e5b1

import Mathlib

theorem solution (z : Int) : z * z ≥ 0 := by
  exact mul_self_nonneg z
