-- Prove2me | solution 1 for RGraphMycielskianSNFCore.rgraph_adj_nonbip_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:47:57.603232+00:00
-- url     : https://prove2.me/submissions/ea1835d2-4d8d-4c7c-9299-77d9ae88e2ee

theorem solution (n m : Nat) (hn : 1 <= n) (hm : n <= m) :
    2 * (n - 1) + 2 + (m - n) = n + m := by
  omega
