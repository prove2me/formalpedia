-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.triangle_free_mu2_phase_transition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:56:03.966329+00:00
-- url     : https://prove2.me/submissions/c910bc5d-5738-452b-914f-dbb1768f28d4

import Theorems.hex_68.hex_9f.Thm_SrgQuantumRicciMasterEquation_mul_ge_mul_of_ge

open SrgQuantumRicciMasterEquation

theorem solution (v k mu : Int) (hv : v ≥ 5) (hk : k ≥ 2) :
    -- Branch 1: mu = 1 -> non-positive ceiling-breaking
    (4 - 2 * k ≤ 0 ∧ (4 - 2 * k) * v < 4) ∧
    -- Branch 2: mu >= 2 -> strictly positive ceiling saturation 1/v
    (mu ≥ 2 → 4 * mu < (2 * k * mu - 4 * k + 4 * mu) * v) := by
  constructor
  · have h1 : (2 * k - 4) * v ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have heq : 4 - (4 - 2 * k) * v = (2 * k - 4) * v + 4 := by grind
    exact ⟨by omega, by omega⟩
  · intro hmu
    have h1 : 2 * k * (mu - 2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h2 : (2 * k * mu - 4 * k + 4 * mu) ≥ 4 * mu := by
      have heq : 2 * k * mu - 4 * k = 2 * k * (mu - 2) := by grind
      omega
    have h3 : 4 * mu * (v - 1) ≥ 4 * 2 * 4 :=
      mul_ge_mul_of_ge (by omega : 4 * mu ≥ 8) (by omega : v - 1 ≥ 4) (by omega) (by omega)
    have h4 : (2 * k * mu - 4 * k + 4 * mu) * v ≥ (4 * mu) * v :=
      mul_ge_mul_of_ge h2 (by omega : v ≥ v) (by omega) (by omega)
    have heq : 4 * mu * v - 4 * mu = 4 * mu * (v - 1) := by grind
    omega
