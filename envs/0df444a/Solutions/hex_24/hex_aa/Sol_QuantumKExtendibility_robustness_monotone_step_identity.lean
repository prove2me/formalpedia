-- Prove2me | solution 1 for QuantumKExtendibility.robustness_monotone_step_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:31:00.246475+00:00
-- url     : https://prove2.me/submissions/3da2d192-503c-49bf-8423-fdcc95e143b4

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (A S r : Int) :
    (A + 1) * (S * S) + A * (A + 1) * (r * r) - A * ((S + r) * (S + r)) =
      (S - A * r) * (S - A * r) := by
  have h1 : (A + 1) * (S * S) = A * (S * S) + S * S := by rw [Int.add_mul, Int.one_mul]
  have h2 : A * (A + 1) * (r * r) = A * A * (r * r) + A * (r * r) := by
    rw [Int.mul_add, Int.mul_one, Int.add_mul]
  have h3 : A * ((S + r) * (S + r)) = A * (S * S) + 2 * (A * (S * r)) + A * (r * r) := by
    have hsq : (S + r) * (S + r) = S * S + 2 * (S * r) + r * r := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm r S]
      have : S * r + S * r = 2 * (S * r) := by rw [Int.two_mul]
      omega
    rw [hsq, Int.mul_add, Int.mul_add]
    have : A * (2 * (S * r)) = 2 * (A * (S * r)) := by ac_rfl
    rw [this]
  have h4 : (S - A * r) * (S - A * r) = S * S - 2 * (A * (S * r)) + A * A * (r * r) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : S * (A * r) = A * (S * r) := by ac_rfl
    have hb : A * r * S = A * (S * r) := by ac_rfl
    have hc : A * r * (A * r) = A * A * (r * r) := by ac_rfl
    rw [ha, hb, hc]
    have : A * (S * r) + A * (S * r) = 2 * (A * (S * r)) := by rw [Int.two_mul]
    omega
  rw [h1, h2, h3, h4]
  omega
