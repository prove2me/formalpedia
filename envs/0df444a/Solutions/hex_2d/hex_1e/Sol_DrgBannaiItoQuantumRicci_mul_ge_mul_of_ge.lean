-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.mul_ge_mul_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:57:21.650571+00:00
-- url     : https://prove2.me/submissions/6420f4df-b8d5-4d75-b3be-2f292163bd50

import Mathlib

theorem solution {a b c d : Int}
    (hab : a ≥ b) (hcd : c ≥ d) (hb : b ≥ 0) (hd : d ≥ 0) : a * c ≥ b * d := by
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hcd), mul_nonneg hb (sub_nonneg.2 hcd), mul_nonneg hd (sub_nonneg.2 hab)]
