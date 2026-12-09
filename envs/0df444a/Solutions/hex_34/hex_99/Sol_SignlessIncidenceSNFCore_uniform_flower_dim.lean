-- Prove2me | solution 1 for SignlessIncidenceSNFCore.uniform_flower_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:06:34.836218+00:00
-- url     : https://prove2.me/submissions/229cf6d1-d48c-4f40-9f6a-8740eab14754

theorem solution (n b : Nat) (hb : 2 ≤ b) (hn : b + 1 ≤ n) :
    (n - b - 1) + 2 + (b - 2) + 1 = n := by omega
