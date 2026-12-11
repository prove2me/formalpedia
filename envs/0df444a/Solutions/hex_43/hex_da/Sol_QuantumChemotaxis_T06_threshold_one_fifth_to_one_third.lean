-- Prove2me | solution 1 for QuantumChemotaxis.T06_threshold_one_fifth_to_one_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:59:38.791367+00:00
-- url     : https://prove2.me/submissions/d8a20474-8379-4ff0-a84b-003b74910727

theorem solution (A : Int) (hA : 1 ≤ A) :
    3 * A + 2 ≤ 5 * A ∧ 3 * A < 3 * A + 2 := by
  refine ⟨by omega, by omega⟩
