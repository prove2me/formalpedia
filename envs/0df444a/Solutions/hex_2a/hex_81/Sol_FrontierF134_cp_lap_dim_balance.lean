-- Prove2me | solution 1 for FrontierF134.cp_lap_dim_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:22:03.691926+00:00
-- url     : https://prove2.me/submissions/a5ec1f65-7dc9-4b42-a044-2cdca9c85ea5

theorem solution (n : Nat) (hn : 2 ≤ n) :
    (n - 1) + 2 + (n - 2) + 1 = 2 * n := by omega
