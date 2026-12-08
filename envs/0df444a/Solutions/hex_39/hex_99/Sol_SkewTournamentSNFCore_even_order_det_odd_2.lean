-- Prove2me | solution 2 for SkewTournamentSNFCore.even_order_det_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:06:20.120381+00:00
-- url     : https://prove2.me/submissions/098eea61-234b-4a99-9174-2101b0445b04

theorem solution (k : Nat) (hk : 1 <= k) : (2 * k - 1) % 2 = 1 := by omega
