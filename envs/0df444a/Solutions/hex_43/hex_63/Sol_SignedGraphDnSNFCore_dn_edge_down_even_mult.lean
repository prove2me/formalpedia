-- Prove2me | solution 1 for SignedGraphDnSNFCore.dn_edge_down_even_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:52:26.304619+00:00
-- url     : https://prove2.me/submissions/d48a5fe9-1e1a-4af9-b77a-002bd984db17

theorem solution (n m : Nat) (hn : 4 <= n) (hm : n <= m) :
    (n - 2) + 2 + (m - n) = m := by
  omega
