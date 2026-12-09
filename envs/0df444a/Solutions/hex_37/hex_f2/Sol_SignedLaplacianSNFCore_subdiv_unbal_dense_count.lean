-- Prove2me | solution 1 for SignedLaplacianSNFCore.subdiv_unbal_dense_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:19:02.676751+00:00
-- url     : https://prove2.me/submissions/38ee47b7-32c1-4aab-9273-0c2b55e07666

theorem solution (n m k : Nat) (hk : 2 <= k) (h2n : 2 * n <= m) :
    ((k - 2) * m + 2 * n) + (m - 2 * n) + n = n + (k - 1) * m := by
  have h1 : k - 1 = (k - 2) + 1 := by omega
  rw [h1, Nat.add_mul, Nat.one_mul]
  omega
