-- Prove2me | solution 1 for MinkowskiQuantumTE.thm3_k4_complex_ring_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:26:55.235937+00:00
-- url     : https://prove2.me/submissions/f3655b37-8dae-4b06-b6cf-ee767995d876

import Definitions.hex_d6.hex_37.Def_MinkowskiQuantumTangElphickCore_8X3BT0

open MinkowskiQuantumTE MinkowskiQuantumTE.ZQ MinkowskiQuantumTE.ZG

theorem solution (S p q r : Int)
    (hS : 0 ≤ S) (hp0 : 0 ≤ p) (hpS : p ≤ S) (hq0 : 0 ≤ q) (hqS : q ≤ S)
    (hr0 : 0 ≤ r) (hrS : r ≤ S) :
    2 * S * S * S - S * (p * p + q * q + r * r) + 2 * p * q * r
      = (S - r) * (2 * S * S - p * p - q * q)
        + r * (S * S - (p - q) * (p - q))
        + S * r * (S - r) ∧
    0 ≤ 2 * S * S * S - S * (p * p + q * q + r * r) + 2 * p * q * r := by
  have hId :
      2 * S * S * S - S * (p * p + q * q + r * r) + 2 * p * q * r
      = (S - r) * (2 * S * S - p * p - q * q)
        + r * (S * S - (p - q) * (p - q))
        + S * r * (S - r) := by
    have hpq : (p - q) * (p - q) = p * p - 2 * (p * q) + q * q := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q p]; omega
    rw [hpq]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
        Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_sub]
    have e1 : S * (2 * S * S) = 2 * S * S * S := by
      rw [Int.mul_assoc 2 S S, Int.mul_left_comm S 2 (S * S), ← Int.mul_assoc 2 S (S * S), ← Int.mul_assoc (2 * S) S S, Int.mul_assoc 2 S S]
    have e2 : r * (2 * S * S) = 2 * (S * S * r) := by
      rw [Int.mul_assoc 2 S S, Int.mul_left_comm r 2 (S * S), Int.mul_comm r (S * S)]
    have e3 : r * (S * S) = S * S * r := Int.mul_comm r (S * S)
    have e4 : S * r * S = S * S * r := by
      rw [Int.mul_right_comm S r S]
    have e5 : S * r * r = S * (r * r) := Int.mul_assoc S r r
    have e6 : r * (2 * (p * q)) = 2 * p * q * r := by
      rw [Int.mul_left_comm r 2 (p * q), Int.mul_comm r (p * q), ← Int.mul_assoc 2 (p * q) r, ← Int.mul_assoc 2 p q]
    omega
  refine ⟨hId, ?_⟩
  rw [hId]
  have hp2 : p * p ≤ S * S := Int.mul_le_mul hpS hpS hp0 hS
  have hq2 : q * q ≤ S * S := Int.mul_le_mul hqS hqS hq0 hS
  have h2S : 2 * S * S = 2 * (S * S) := Int.mul_assoc 2 S S
  have ht1 : 0 ≤ (S - r) * (2 * S * S - p * p - q * q) :=
    Int.mul_nonneg (by omega) (by omega)
  have hpq_sq : (p - q) * (p - q) ≤ S * S := by
    by_cases hle : q ≤ p
    · exact Int.mul_le_mul (by omega) (by omega) (by omega) hS
    · have eq : (p - q) * (p - q) = (q - p) * (q - p) := by
        have : p - q = -(q - p) := by omega
        rw [this, Int.neg_mul_neg]
      rw [eq]
      exact Int.mul_le_mul (by omega) (by omega) (by omega) hS
  have ht2 : 0 ≤ r * (S * S - (p - q) * (p - q)) :=
    Int.mul_nonneg hr0 (by omega)
  have ht3 : 0 ≤ S * r * (S - r) :=
    Int.mul_nonneg (Int.mul_nonneg hS hr0) (by omega)
  omega
