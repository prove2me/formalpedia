-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm28_global_mlsi_phase_jump_strict_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:39:01.225783+00:00
-- url     : https://prove2.me/submissions/142463b7-e54f-4cbe-9a5d-0ece0a493522

import Mathlib

theorem solution :
    (1 * 7 < (2 * 5 : Int)) /\ (5 * 69 < (7 * 50 : Int)) /\ (50 < (69 : Int))  := by
  intros
  and_intros <;> first | decide | omega | ring | nlinarith
