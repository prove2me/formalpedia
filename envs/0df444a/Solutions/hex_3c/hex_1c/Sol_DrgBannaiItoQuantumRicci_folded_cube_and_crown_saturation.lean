-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.folded_cube_and_crown_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:35:05.591701+00:00
-- url     : https://prove2.me/submissions/88b36e5f-e1f3-47fc-84ab-693f81c3babf

import Mathlib

theorem solution (n v : Int) (hn : n ≥ 4) (hv : v ≥ 8) :
    (4 * 2 < (2 * n * 2 - 4 * n + 8) * v) ∧
    (4 * (n - 2) < (2 * (n - 1) * (n - 2) - 4 * (n - 1) + 4 * (n - 2)) * (2 * n)) := by
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 hv), mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 hn)]
