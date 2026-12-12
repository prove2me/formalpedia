-- Prove2me | solution 1 for StabilizerExtentGeometry.strange_G_case5_poisson_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:08:27.25228+00:00
-- url     : https://prove2.me/submissions/35eedc70-1be0-4568-8205-527a0dd8efb8

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution (n k : Nat) (hk : k ≤ n) :
    2 ^ (n - k) * 3 ^ k ≤ G_strange n k := by
  have hpow34 : ∀ m : Nat, 3 ^ m ≤ 4 ^ m := fun m => Nat.pow_le_pow_left (by decide) m
  have h4pow : ∀ m : Nat, 4 ^ m = 2 ^ (2 * m) := fun m => by rw [Nat.pow_mul]
  unfold G_strange
  by_cases hev : k % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hk_eq : k = 2 * (k / 2) := by omega
    have h2 : 2 ^ n = 2 ^ (n - k) * 4 ^ (k / 2) := by
      have hsum : n = (n - k) + 2 * (k / 2) := by omega
      rw [h4pow, ← Nat.pow_add, ← hsum]
    have h3 : 3 ^ k = 3 ^ (k / 2) * 3 ^ (k / 2) := by
      rw [← Nat.pow_add]
      have : k / 2 + k / 2 = k := by omega
      rw [this]
    rw [h2, h3]
    have lhs_re : 2 ^ (n - k) * (3 ^ (k / 2) * 3 ^ (k / 2)) = (2 ^ (n - k) * 3 ^ (k / 2)) * 3 ^ (k / 2) := by ac_rfl
    have rhs_re : 2 ^ (n - k) * 4 ^ (k / 2) * 3 ^ (k / 2) = (2 ^ (n - k) * 3 ^ (k / 2)) * 4 ^ (k / 2) := by ac_rfl
    rw [lhs_re, rhs_re]
    exact Nat.mul_le_mul_left _ (hpow34 (k / 2))
  · simp only [hev, ↓reduceIte]
    have h2 : 2 ^ (n - 1) = 2 ^ (n - k) * 4 ^ (k / 2) := by
      have hsum : n - 1 = (n - k) + 2 * (k / 2) := by omega
      rw [h4pow, ← Nat.pow_add, ← hsum]
    have h3 : 3 ^ k = 3 ^ (k / 2 + 1) * 3 ^ (k / 2) := by
      rw [← Nat.pow_add]
      have : k / 2 + 1 + k / 2 = k := by omega
      rw [this]
    rw [h2, h3]
    have lhs_re : 2 ^ (n - k) * (3 ^ (k / 2 + 1) * 3 ^ (k / 2)) =
        (2 ^ (n - k) * 3 ^ (k / 2 + 1)) * 3 ^ (k / 2) := by ac_rfl
    have rhs_re : 2 ^ (n - k) * 4 ^ (k / 2) * 3 ^ (k / 2 + 1) =
        (2 ^ (n - k) * 3 ^ (k / 2 + 1)) * 4 ^ (k / 2) := by ac_rfl
    rw [lhs_re, rhs_re]
    exact Nat.mul_le_mul_left _ (hpow34 (k / 2))
