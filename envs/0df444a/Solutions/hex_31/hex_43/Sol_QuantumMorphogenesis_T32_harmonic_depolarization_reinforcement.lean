-- Prove2me | solution 1 for QuantumMorphogenesis.T32_harmonic_depolarization_reinforcement
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:19:17.545769+00:00
-- url     : https://prove2.me/submissions/7d269a91-0fb9-4fc0-98d4-444f9c7718ff

import Mathlib

theorem solution (gz D kc2 : Int) (hgz : 0 < gz) (hD : 0 < D) (hk : 0 < kc2) :
    0 < gz ∧ gz < gz + 4 * (D * kc2) := by
  refine ⟨hgz, ?_⟩
  have := mul_pos hD hk
  linarith
