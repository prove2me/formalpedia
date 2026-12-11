-- Prove2me | solution 1 for QuantumChannelDiscrimination.ad_equal_prior_un_c1_tangency
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:07:08.693601+00:00
-- url     : https://prove2.me/submissions/e1fb18b0-0f4b-4e42-9a3f-1ef7ae5a2823

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (s D : Int) :
    (D * D) * (D * D) - 4 * (s * s) * (D * D - s * s) =
      (D * D - 2 * (s * s)) * (D * D - 2 * (s * s)) := by
  generalize hX : D * D = X
  generalize hY : s * s = Y
  have h1 : 4 * Y * (X - Y) = 4 * (X * Y) - 4 * (Y * Y) := by
    rw [Int.mul_sub]
    have ha : 4 * Y * X = 4 * (X * Y) := by ac_rfl
    have hb : 4 * Y * Y = 4 * (Y * Y) := by ac_rfl
    rw [ha, hb]
  have h2 : (X - 2 * Y) * (X - 2 * Y) = X * X - 4 * (X * Y) + 4 * (Y * Y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : X * (2 * Y) = 2 * (X * Y) := by ac_rfl
    have hb : 2 * Y * X = 2 * (X * Y) := by ac_rfl
    have hc : 2 * Y * (2 * Y) = 4 * (Y * Y) := by
      have : (2 : Int) * 2 = 4 := by omega
      calc 2 * Y * (2 * Y) = (2 * 2) * (Y * Y) := by ac_rfl
        _ = 4 * (Y * Y) := by rw [this]
    rw [ha, hb, hc]; omega
  rw [h1, h2]; omega
