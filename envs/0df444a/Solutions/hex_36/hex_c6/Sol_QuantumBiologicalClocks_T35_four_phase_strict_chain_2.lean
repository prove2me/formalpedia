-- Prove2me | solution 2 for QuantumBiologicalClocks.T35_four_phase_strict_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:20:43.09877+00:00
-- url     : https://prove2.me/submissions/b223a328-c1c9-4581-83ec-24f2afd3e777

theorem solution (Om S : Int) (hS : 0 < S) (hOm : S < 2 * Om) :
    0 < S ∧ S < 5 * S ∧ 5 * S < S + 8 * Om := by
  exact ⟨by omega, by omega, by omega⟩
