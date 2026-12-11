-- Prove2me | solution 2 for QuantumImmunology.T14_red_queen_strict_rotation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:54:22.767997+00:00
-- url     : https://prove2.me/submissions/8a9f65bc-630d-43a8-9e4c-5d1450f36875

theorem solution (alpha L : Int) (ha : 0 < alpha) (hL : 0 < L) :
    0 < alpha * L := by
  exact Int.mul_pos ha hL
