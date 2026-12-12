-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T09_family_B_edge_budget_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:45:40.927314+00:00
-- url     : https://prove2.me/submissions/29a7da29-42d6-4949-a454-e36f46e58dd2

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w ell : Nat) (hw : 4 ≤ w) :
    ell * ((2 * w - 1) * (2 * w - 2)) = 2 * ((2 * w - 3) * (ell * w) + ell) := by
  have h1 : (2 * w - 1) * (2 * w - 2) = 2 * ((2 * w - 3) * w + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 4 := ⟨w - 4, by omega⟩
    have s1 : 2 * (k + 4) - 1 = 2 * k + 7 := by omega
    have s2 : 2 * (k + 4) - 2 = 2 * k + 6 := by omega
    have s3 : 2 * (k + 4) - 3 = 2 * k + 5 := by omega
    rw [s1, s2, s3]
    have hc1 : 2 * k * (2 * k) = 4 * (k * k) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc, ← Nat.mul_assoc]
    have hc2 : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  rw [h1]
  have h2 : ell * (2 * ((2 * w - 3) * w + 1)) = 2 * (ell * ((2 * w - 3) * w) + ell) := by
    rw [← Nat.mul_assoc, Nat.mul_comm ell 2, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  rw [h2]
  have h3 : ell * ((2 * w - 3) * w) = (2 * w - 3) * (ell * w) := by
    rw [← Nat.mul_assoc, Nat.mul_comm ell (2 * w - 3), Nat.mul_assoc]
  rw [h3]
