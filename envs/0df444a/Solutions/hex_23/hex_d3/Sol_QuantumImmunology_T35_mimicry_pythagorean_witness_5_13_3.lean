-- Prove2me | solution 3 for QuantumImmunology.T35_mimicry_pythagorean_witness_5_13
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:00:54.441921+00:00
-- url     : https://prove2.me/submissions/208514c0-353d-4edd-8fb1-0c07096f13c1

theorem solution :
    ((-124 : Int) * 1 + 30 * 5 = 26 * 1) ∧
    (30 * 1 + 20 * 5 = 26 * 5) ∧
    (1 * 1 + 5 * 5 = 26) := by
  decide
