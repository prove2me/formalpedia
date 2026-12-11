-- Prove2me | solution 2 for QuantumBiologicalClocks.T21_alpha_tur_threshold_equals_five
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:17:31.546658+00:00
-- url     : https://prove2.me/submissions/8d0a1af7-b23d-48f0-a2fa-676efbe53c17

theorem solution (p q : Int) (_hq : 0 < q) :
    (3 * (3 * q + p) ≤ 4 * (q + p) ↔ 5 * q ≤ p) ∧
    (3 * (3 * q + p) > 4 * (q + p) ↔ p < 5 * q) := by
  refine ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
