-- Prove2me | solution 1 for QuantumChemotaxis.T21_quantum_shatters_asymmetric_reset_r1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:03:18.0277+00:00
-- url     : https://prove2.me/submissions/3832c15d-e88f-4191-a1f0-f429884f250e

theorem solution :
    345 * 27 > 16 * 512 ∧ 345 * 27 = 9315 ∧ 16 * 512 = 8192 := by
  refine ⟨by omega, by omega, by omega⟩
