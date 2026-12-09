-- Prove2me | solution 1 for LineSubdivisionCore.subdiv_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:50:13.079173+00:00
-- url     : https://prove2.me/submissions/bb387cba-2e3e-47a8-9bf6-be4b519e49da

theorem solution (n m k r : Nat) (hn : 1 ≤ n) (hconn : n - 1 ≤ m) (hk : 2 ≤ k)
    (hr : r ≤ m - (n - 1)) :
    ((k - 2) * m + 2 * (n - 1)) + ((m - (n - 1)) - r) + r + 1 = n + (k - 1) * m := by
  have hm : (k - 2) * m + m = (k - 1) * m := by
    have : (k - 2) + 1 = k - 1 := by omega
    calc
      (k - 2) * m + m = (k - 2) * m + 1 * m := by rw [Nat.one_mul]
      _ = ((k - 2) + 1) * m := by rw [← Nat.add_mul]
      _ = (k - 1) * m := by rw [this]
  omega
