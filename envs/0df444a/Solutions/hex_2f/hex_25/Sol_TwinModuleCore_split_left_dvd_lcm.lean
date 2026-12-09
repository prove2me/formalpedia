-- Prove2me | solution 1 for TwinModuleCore.split_left_dvd_lcm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:20:02.687789+00:00
-- url     : https://prove2.me/submissions/63032e7d-0464-47a8-b5ce-98fe20eb879c

theorem solution (a b : Nat) :
    a ∣ Nat.lcm a (a + b) :=
  Nat.dvd_lcm_left a (a + b)
