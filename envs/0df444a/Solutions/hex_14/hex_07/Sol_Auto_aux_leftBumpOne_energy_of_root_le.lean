-- Prove2me | solution 1 for Auto.aux_leftBumpOne_energy_of_root_le
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:46:05.535234+00:00
-- url     : https://prove2.me/submissions/56e24f36-534e-4215-adf3-935e68397f4c

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(E S V : ℝ≥0∞)
    (h : E ^ ((2 : ℝ)⁻¹) ≤ 2 * S ^ ((2 : ℝ)⁻¹) + V) :
    E ≤ 8 * S + 2 * V ^ (2 : ℝ) := by
  have hE : E = (E ^ ((2 : ℝ)⁻¹)) ^ 2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hS : (2 * S ^ ((2 : ℝ)⁻¹)) ^ 2 = 4 * S := by
    rw [mul_pow, ← ENNReal.rpow_natCast (S ^ ((2 : ℝ)⁻¹)), ← ENNReal.rpow_mul]; norm_num
  have hsq : ∀ u v : ℝ≥0∞, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    intro u v
    rcases eq_or_ne u ⊤ with rfl | hu
    · simp
    rcases eq_or_ne v ⊤ with rfl | hv
    · simp
    lift u to ℝ≥0 using hu
    lift v to ℝ≥0 using hv
    have : ((u : ℝ) + v) ^ 2 ≤ 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by nlinarith [sq_nonneg ((u : ℝ) - v)]
    have h2 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by exact_mod_cast this
    exact_mod_cast h2
  rw [ENNReal.rpow_two]
  calc E = (E ^ ((2 : ℝ)⁻¹)) ^ 2 := hE
    _ ≤ (2 * S ^ ((2 : ℝ)⁻¹) + V) ^ 2 := by gcongr
    _ ≤ 2 * ((2 * S ^ ((2 : ℝ)⁻¹)) ^ 2 + V ^ 2) := hsq _ _
    _ = 8 * S + 2 * V ^ 2 := by rw [hS]; ring
