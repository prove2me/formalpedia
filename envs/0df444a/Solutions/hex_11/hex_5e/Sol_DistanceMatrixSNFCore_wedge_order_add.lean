-- Prove2me | solution 1 for DistanceMatrixSNFCore.wedge_order_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:45:46.426229+00:00
-- url     : https://prove2.me/submissions/fc8fbf2c-c189-4bf9-962a-3028c8d2e62f

theorem solution (n1 n2 : Nat) (h1 : n1 ≥ 1) (h2 : n2 ≥ 1) :
    1 + (n1 - 1) + (n2 - 1) = n1 + n2 - 1 := by
  omega
