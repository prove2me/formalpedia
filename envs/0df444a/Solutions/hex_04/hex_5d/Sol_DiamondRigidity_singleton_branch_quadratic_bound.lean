-- Prove2me | solution 1 for DiamondRigidity.singleton_branch_quadratic_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:39:35.787828+00:00
-- url     : https://prove2.me/submissions/fb3737a9-388d-4bac-a7db-5d2f8e3e3875

import Mathlib.Tactic.Linarith
theorem solution (n r1 : Nat)
    (hr1_lo : 2 ≤ r1) (hr1_hi : r1 + 1 ≤ n) :
    1 + r1 * (n - r1 + 1) ≥ 2 * n - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = r1 + 1 + k := ⟨n - (r1+1), by omega⟩
  have : r1 + 1 + k - r1 + 1 = k + 2 := by omega
  rw [this]
  have h : 2 * (r1 + 1 + k) - 1 = 2*r1 + 2*k + 1 := by omega
  rw [h]
  nlinarith [Nat.mul_le_mul_right k hr1_lo]
