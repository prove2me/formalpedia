-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.multipartite_c_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:54:06.972597+00:00
-- url     : https://prove2.me/submissions/68811dc5-83a7-4a8f-a3c2-f6818b43f132

theorem solution (m : Nat) (hm : m ≥ 1) :
    (2 * m - 1) % 2 = 1 := by
  omega
