-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm29_general_N_ge_3_saturation_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:42:49.752634+00:00
-- url     : https://prove2.me/submissions/adeb1abf-0f73-4ccf-a0bd-f3126541361e

theorem solution (N : Int) :
    (2 + 3 + 1 + 2 * (N - 3) = 2 * N) /\ (N * 2 = 2 * N) /\ ((3 : Int) > 2) /\ ((2 : Int) > 1) := by
  refine ⟨by grind, by grind, by decide, by decide⟩
