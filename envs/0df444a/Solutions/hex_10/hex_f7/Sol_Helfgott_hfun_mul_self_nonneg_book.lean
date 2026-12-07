-- Prove2me | solution 1 for Helfgott.hfun_mul_self_nonneg_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T14:24:04.473526+00:00
-- url     : https://prove2.me/submissions/4b70dece-1ebb-4158-8bcd-0dc0b41188e9

import Mathlib
import Definitions.hex_f0.hex_95.Def_Helfgott_GhatY
open Real Set MeasureTheory Filter Topology
open Helfgott

theorem solution {z : ℝ} (hz : 0 < z) :
    (0.276 * z ^ (5 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) +
        1234 * z ^ (2 / 3 : ℝ) * Real.log z = hfun z * z) ∧
    (∀ {u : ℝ}, 1 ≤ u → 0 ≤ hfun u) := by
  constructor
  · unfold hfun
    have e1 : z ^ (5 / 6 : ℝ) = z ^ (-1 / 6 : ℝ) * z := by
      rw [← Real.rpow_add_one hz.ne']; norm_num
    have e2 : z ^ (2 / 3 : ℝ) = z ^ (-1 / 3 : ℝ) * z := by
      rw [← Real.rpow_add_one hz.ne']; norm_num
    rw [e1, e2]; ring
  · intro u hu
    unfold hfun
    have := Real.log_nonneg hu
    positivity
