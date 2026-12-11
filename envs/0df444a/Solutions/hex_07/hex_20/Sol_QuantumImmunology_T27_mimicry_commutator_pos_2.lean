-- Prove2me | solution 2 for QuantumImmunology.T27_mimicry_commutator_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:58:32.895917+00:00
-- url     : https://prove2.me/submissions/fd72bc32-05a0-495b-bf7b-a2632af25dad

theorem solution (x S : Int) (hlo : 0 < x) (hhi : x < S) :
    0 < 2 * (x * (S - x)) := by
  exact Int.mul_pos (by omega) (Int.mul_pos hlo (by omega))
