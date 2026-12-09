-- Prove2me | solution 1 for SignedLaplacianSNFCore.odd_order_mod2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:17:50.21684+00:00
-- url     : https://prove2.me/submissions/e1286b16-ccb0-4904-9ccb-4eb27aaa8a75

theorem solution (k : Nat) : (2 * k + 1) % 2 = 1 := by omega
