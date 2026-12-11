-- Prove2me | solution 2 for QuantumMorphogenesis.T32_harmonic_depolarization_reinforcement
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:25:46.136394+00:00
-- url     : https://prove2.me/submissions/27d2f13f-cc48-412e-b487-faf6c0e667ad

import Theorems.hex_b5.hex_1b.Thm_QuantumMorphogenesis_mul_pos_int

open QuantumMorphogenesis

theorem solution (gz D kc2 : Int) (hgz : 0 < gz) (hD : 0 < D) (hk : 0 < kc2) :
    0 < gz ∧ gz < gz + 4 * (D * kc2) := by
  have p : 0 < D * kc2 := mul_pos_int hD hk
  refine ⟨hgz, by omega⟩
