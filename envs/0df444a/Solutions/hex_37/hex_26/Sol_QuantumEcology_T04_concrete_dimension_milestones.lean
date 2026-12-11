-- Prove2me | solution 1 for QuantumEcology.T04_concrete_dimension_milestones
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:13:58.59298+00:00
-- url     : https://prove2.me/submissions/f6f4e1be-55e8-4530-8b68-05edd88edea3

theorem solution :
    (2 * 2 = 4) ∧ (3 * 3 = 9) ∧ (4 * 4 = 16) ∧ (5 * 5 = 25) := by
  refine ⟨by decide, by decide, by decide, by decide⟩
