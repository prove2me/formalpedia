-- Prove2me | solution 1 for TwinModuleCore.split_sum_dvd_lcm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:20:19.386222+00:00
-- url     : https://prove2.me/submissions/d00dba77-1bfb-4dd7-bef6-a410e7aee0b3

theorem solution (a b : Nat) :
    (a + b) ∣ Nat.lcm a (a + b) :=
  Nat.dvd_lcm_right a (a + b)
