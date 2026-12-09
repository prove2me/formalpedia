-- Prove2me | solution 1 for SignedLaplacianSNFCore.subdiv_det_exp_dense
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:20:03.519917+00:00
-- url     : https://prove2.me/submissions/e2842723-1a6d-4253-a7e3-17f0e2fa56fc

theorem solution (n m : Nat) (h2n : 2 * n <= m) :
    (m - 2 * n) + n = m - n := by omega
