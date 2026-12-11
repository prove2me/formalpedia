-- Prove2me | solution 1 for LogConcaveBarriers.pow_add_one_ge_two_terms
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:41:03.356223+00:00
-- url     : https://prove2.me/submissions/5fbd17b7-236b-43f3-a417-d6ff7ca190d4

theorem solution (k n : Nat) :
    (k + 1) ^ (n + 1) ≥ k ^ (n + 1) + (n + 1) * k ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : (k + 1) ^ (m + 2) = (k + 1) ^ (m + 1) * (k + 1) := rfl
    have h2 : (k + 1) ^ (m + 1) * (k + 1) ≥ (k ^ (m + 1) + (m + 1) * k ^ m) * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) ih
    have h3 : (k ^ (m + 1) + (m + 1) * k ^ m) * (k + 1) =
              k ^ (m + 1) * k + (m + 1) * (k ^ m * k) + k ^ (m + 1) + (m + 1) * k ^ m := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
      omega
    have h4 : k ^ (m + 1) * k = k ^ (m + 2) := rfl
    have h5 : k ^ m * k = k ^ (m + 1) := rfl
    rw [h4, h5] at h3
    have h6 : (m + 1) * k ^ (m + 1) + k ^ (m + 1) = (m + 2) * k ^ (m + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      have h7 : (m + 1) * k ^ (m + 1) = m * k ^ (m + 1) + k ^ (m + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h8 : (m + 2) * k ^ (m + 1) = m * k ^ (m + 1) + 2 * k ^ (m + 1) := by
        rw [Nat.add_mul]
      omega
    change (k + 1) ^ (m + 2) ≥ k ^ (m + 2) + (m + 2) * k ^ (m + 1)
    rw [h1]
    omega
