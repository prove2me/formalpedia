-- Prove2me | solution 1 for FrontierF135.halved_dist_rank_nullity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:27:46.349643+00:00
-- url     : https://prove2.me/submissions/d620d7f4-c95d-4f98-a47c-e730f589514d

theorem solution (d N : Nat) (h : d + 1 ≤ N) :
    (d + 1) + (N - d - 1) = N := by omega
