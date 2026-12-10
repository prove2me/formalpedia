-- Prove2me | solution 1 for QuantumMolecularMotors.T22_a_peak_rational_bracketing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:18:10.567788+00:00
-- url     : https://prove2.me/submissions/853e6483-b829-461b-aa2a-3248c5dbf388

theorem solution :
    37 * 37 + 6 * 37 * 10 < 36 * 100 ∧
    371 * 371 + 6 * 371 * 100 > 36 * 10000 := by
  exact ⟨by decide, by decide⟩
