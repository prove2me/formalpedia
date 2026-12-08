-- Prove2me | solution 1 for RGraphMycielskianSNFCore.coupling_dim_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:45:22.073868+00:00
-- url     : https://prove2.me/submissions/e418505a-e11c-471c-91f7-556045b476b3

theorem solution (n m : Nat) (h1 : n - 1 <= m) (h2 : m - (n - 1) <= n - 1) :
    (m - (n - 1)) + ((n - 1) - (m - (n - 1))) + (m - (n - 1)) = m := by
  omega
