-- Prove2me | solution 2 for QuantumImmunology.T15_red_queen_rational_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:54:34.082578+00:00
-- url     : https://prove2.me/submissions/01a4c4e3-fb00-4c8a-a8b7-27bfcf302ba7

theorem solution :
    let r2_num := (9 : Int)
    let den := (25 : Int)
    let dr := den - r2_num -- 16
    let L2_num := r2_num * r2_num -- 81
    dr * dr = 256 ∧ L2_num = 81 ∧ 0 < dr := by
  decide
