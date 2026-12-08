-- Prove2me | solution 1 for RGraphMycielskianSNFCore.rgraph_adj_bip_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:47:32.67972+00:00
-- url     : https://prove2.me/submissions/8b5c62ab-2e19-4f94-bdc7-f60d607ebb47

theorem solution (n m : Nat) (hn : 1 <= n) (hm : n - 1 <= m) :
    2 * (n - 1) + 1 + (m + 1 - n) = n + m := by
  omega
