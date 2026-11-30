-- Prove2me | solution 1 for Auto.aux_leftBumpOne_kappa_card_le
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:50:24.126229+00:00
-- url     : https://prove2.me/submissions/e831836a-6040-4c5b-a8ae-c341b0391451

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{J : ℕ}
    (t : Fin (J + 1) → ℝ) (_htpos : ∀ j, 0 < t j)
    (kappa : Finset ℤ)
    (hkappa : ∀ k, k ∈ kappa ↔ ∃ j,
      (2 : ℝ) ^ k ≤ t j ∧ t j < (2 : ℝ) ^ (k + 1)) :
    kappa.card ≤ J + 1 := by
  classical
  have hex : ∀ k ∈ kappa, ∃ j, (2 : ℝ) ^ k ≤ t j ∧ t j < (2 : ℝ) ^ (k + 1) := fun k hk => (hkappa k).mp hk
  choose! f hf using hex
  have hinj : Set.InjOn f kappa := by
    intro k hk l hl hkl
    have h1 := hf k hk
    have h2 := hf l hl
    rw [hkl] at h1
    have a1 : k < l + 1 := by
      have : (2 : ℝ) ^ k < (2 : ℝ) ^ (l + 1) := lt_of_le_of_lt h1.1 h2.2
      exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
    have a2 : l < k + 1 := by
      have : (2 : ℝ) ^ l < (2 : ℝ) ^ (k + 1) := lt_of_le_of_lt h2.1 h1.2
      exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
    omega
  have := Finset.card_le_card_of_injOn f (fun k _ => Finset.mem_univ (f k)) hinj
  simpa using this
