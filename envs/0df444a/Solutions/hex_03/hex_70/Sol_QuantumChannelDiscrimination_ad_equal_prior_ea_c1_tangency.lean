-- Prove2me | solution 1 for QuantumChannelDiscrimination.ad_equal_prior_ea_c1_tangency
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:06:57.402833+00:00
-- url     : https://prove2.me/submissions/c34f51aa-439b-462d-924e-351667b4342e

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (s D : Int) :
    2 * (D * D) - 2 * (s * (2 * D - s)) = 2 * ((D - s) * (D - s)) := by
  have h1 : s * (2 * D - s) = 2 * (D * s) - s * s := by
    rw [Int.mul_sub]
    have : s * (2 * D) = 2 * (D * s) := by ac_rfl
    rw [this]
  have h2 : (D - s) * (D - s) = D * D - 2 * (D * s) + s * s := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s D]
    have : D * s + D * s = 2 * (D * s) := by rw [Int.two_mul]
    omega
  rw [h1, h2, Int.mul_sub, Int.mul_add, Int.mul_sub]; omega
