-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T10_substrate_nonmonotonicity_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:01:55.373952+00:00
-- url     : https://prove2.me/submissions/ee21dfdd-9470-479a-865b-b178522ef477

theorem solution :
    (1 * 81 < 17 * 5) ∧ (17 * 4 < 81) ∧ (4 * 4 + 1 = 17) ∧ ((4 * 2 + 1) * (4 * 2 + 1) = 81) := by
  decide
