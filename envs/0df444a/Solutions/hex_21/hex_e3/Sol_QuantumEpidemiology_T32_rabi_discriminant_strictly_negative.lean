-- Prove2me | solution 1 for QuantumEpidemiology.T32_rabi_discriminant_strictly_negative
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:25:20.487393+00:00
-- url     : https://prove2.me/submissions/b184d0ad-051f-4543-8ea1-39e332374ba0

import Mathlib

theorem solution (c w : Int) (hc : c ≠ 0) (hw : w ≠ 0) :
    0 < (w * w) * (1024 * ((w * w) * (w * w)) - 832 * ((c * c) * (w * w)) + 512 * ((c * c) * (c * c))) := by
  have h1 : 0 < w * w := mul_self_pos.mpr hw
  have h2 : 0 < c * c := mul_self_pos.mpr hc
  apply mul_pos h1
  nlinarith [sq_nonneg (c*c - w*w), mul_pos h1 h2, mul_pos h1 h1, mul_pos h2 h2]
