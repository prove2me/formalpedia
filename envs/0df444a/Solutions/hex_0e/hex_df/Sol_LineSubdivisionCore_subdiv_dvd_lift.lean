-- Prove2me | solution 1 for LineSubdivisionCore.subdiv_dvd_lift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:50:24.358909+00:00
-- url     : https://prove2.me/submissions/f3b0c017-e8ed-40d8-819e-0b74e7e20213

theorem solution (k s1 s2 : Nat) (h : s1 ∣ s2) :
    (k * s1) ∣ (k * s2) :=
  Nat.mul_dvd_mul_left k h
