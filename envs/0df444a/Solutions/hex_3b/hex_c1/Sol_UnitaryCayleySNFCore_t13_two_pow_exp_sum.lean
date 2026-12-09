-- Prove2me | solution 1 for UnitaryCayleySNFCore.t13_two_pow_exp_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:00:10.746781+00:00
-- url     : https://prove2.me/submissions/1b7ee66b-daed-404b-a25f-f7922279020d

theorem solution (n : Nat) (hn : n >= 8) :
    2 + (n - 4) + 2 = n := by omega
