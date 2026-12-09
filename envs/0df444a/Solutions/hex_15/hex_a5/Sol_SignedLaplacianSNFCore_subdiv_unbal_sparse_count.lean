-- Prove2me | solution 1 for SignedLaplacianSNFCore.subdiv_unbal_sparse_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:19:19.218284+00:00
-- url     : https://prove2.me/submissions/5f536267-9132-44be-8f49-1c9188717ac6

theorem solution (n m k : Nat) (hmn : n <= m) (hm2 : m <= 2 * n) :
    (k - 1) * m + (2 * n - m) + (m - n) = n + (k - 1) * m := by omega
