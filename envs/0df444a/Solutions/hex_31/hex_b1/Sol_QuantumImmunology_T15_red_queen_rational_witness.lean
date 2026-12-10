-- Prove2me | solution 1 for QuantumImmunology.T15_red_queen_rational_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:38:05.634759+00:00
-- url     : https://prove2.me/submissions/cee72b74-ad3a-4e5e-8b3a-f86bd698a84f

import Mathlib.Tactic.NormNum
theorem solution :
    let r2_num := (9 : Int)
    let den := (25 : Int)
    let dr := den - r2_num
    let L2_num := r2_num * r2_num
    dr * dr = 256 ∧ L2_num = 81 ∧ 0 < dr := by
  intro r2_num den dr L2_num
  simp only [r2_num, den, dr, L2_num]
  norm_num
