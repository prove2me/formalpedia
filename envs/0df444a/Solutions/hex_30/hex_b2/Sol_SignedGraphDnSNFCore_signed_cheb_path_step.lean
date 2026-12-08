-- Prove2me | solution 1 for SignedGraphDnSNFCore.signed_cheb_path_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:55:32.758743+00:00
-- url     : https://prove2.me/submissions/d9bc7686-2037-4b6f-82b5-bfa25ef06b90

theorem solution (x u1 u0 : Int) :
    (x + 1) * u1 - u0 = x * u1 + (u1 - u0) := by
  rw [Int.add_mul, Int.one_mul]
  omega
