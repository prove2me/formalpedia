-- Prove2me | solution 1 for QuantumMolecularMotors.T30_reentrant_witness_A1_super_poissonian
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:20:17.985065+00:00
-- url     : https://prove2.me/submissions/65991b7c-0580-4874-9a4a-4d888b339735

theorem solution :
    (1 * 16 * 3 - 49) = -1 ∧ 4 * (16 + 49) = 260 ∧ -1 < 0 := by
  exact ⟨by decide, by decide, by decide⟩
