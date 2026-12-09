-- Prove2me | solution 1 for GromovDistanceSNFCore.uniform_odd_cactus_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:07:42.84556+00:00
-- url     : https://prove2.me/submissions/b567c1bf-2911-4873-a7cf-f95901e9b150

theorem solution (k b : Nat) (hk : 1 <= k) (hb : 2 <= b) :
    (b * (2 * k - 1) + 2) + (b - 2) + 1 = 1 + b * (2 * k) := by
  have h1 : b * (2 * k - 1) + b = b * (2 * k) := by
    calc
      b * (2 * k - 1) + b = b * (2 * k - 1) + b * 1 := by rw [Nat.mul_one]
      _ = b * ((2 * k - 1) + 1) := by rw [← Nat.mul_add]
      _ = b * (2 * k) := by
          have : (2 * k - 1) + 1 = 2 * k := by omega
          rw [this]
  omega
