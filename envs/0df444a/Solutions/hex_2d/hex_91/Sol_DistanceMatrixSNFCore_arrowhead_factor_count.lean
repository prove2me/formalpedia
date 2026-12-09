-- Prove2me | solution 1 for DistanceMatrixSNFCore.arrowhead_factor_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:46:30.488771+00:00
-- url     : https://prove2.me/submissions/3268d1ef-9703-4c1c-a533-1cd004e4682c

theorem solution (n b : Nat) (hb : b ≥ 2) (hn : n ≥ b + 1) :
    (n - b + 1) + (b - 2) + 1 = n := by
  omega
