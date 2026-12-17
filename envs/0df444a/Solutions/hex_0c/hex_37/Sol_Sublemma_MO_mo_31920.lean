-- Prove2me | solution 1 for Sublemma.MO.mo_31920
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:35.149072+00:00
-- url     : https://prove2.me/submissions/70129835-cfc6-4ca9-b24a-41be7bea304e

import Mathlib
import Definitions.hex_72.hex_8b.Def_Sublemma_Rem_mo_31920

set_option autoImplicit false

open Problem

open Problem

theorem OMA.aux_d_cos (r : ℝ) :
    deriv (fun u : ℝ => r * Real.cos u) = fun s => r * (-Real.sin s) := by
  funext s
  exact ((Real.hasDerivAt_cos s).const_mul r).deriv

theorem OMA.aux_d_sin (r : ℝ) :
    deriv (fun u : ℝ => r * Real.sin u) = fun s => r * Real.cos s := by
  funext s
  exact ((Real.hasDerivAt_sin s).const_mul r).deriv

theorem OMA.aux_d_nsin (r : ℝ) :
    deriv (fun u : ℝ => r * (-Real.sin u)) = fun s => r * (-Real.cos s) := by
  funext s
  exact (((Real.hasDerivAt_sin s).neg).const_mul r).deriv

theorem OMA.aux_f0 (r h : ℝ) : (fun u : ℝ => latitude r h u 0) = fun u => r * Real.cos u := by
  funext u
  simp [latitude]

theorem OMA.aux_f1 (r h : ℝ) : (fun u : ℝ => latitude r h u 1) = fun u => r * Real.sin u := by
  funext u
  simp [latitude]

theorem OMA.aux_f2 (r h : ℝ) : (fun u : ℝ => latitude r h u 2) = fun _ => h := by
  funext u
  simp [latitude]

theorem solution : ∀ (r h : ℝ) (hr : 0 < r) (hh : r^2+h^2 = 1) (t : ℝ),
    sqNorm (latitude r h t) = 1 ∧ latitude r h (t+2*Real.pi) = latitude r h t ∧
    sqNorm (fun i => deriv (fun s => latitude r h s i) t) = r^2 ∧
    sqNorm (tangentAcceleration r h t)/r^4 = h^2/r^2 := by
  intro r h hr hh t
  have hcs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hr0 : r ≠ 0 := ne_of_gt hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sqNorm, latitude, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hcs, hh]
  · simp only [latitude, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp only [sqNorm, OMA.aux_f0, OMA.aux_f1, OMA.aux_f2, OMA.aux_d_cos, OMA.aux_d_sin,
      deriv_const]
    nlinarith [hcs, hh]
  · have e0 : tangentAcceleration r h t 0 = r * (-Real.cos t) + r ^ 2 * (r * Real.cos t) := by
      simp only [tangentAcceleration, OMA.aux_f0, OMA.aux_d_cos, OMA.aux_d_nsin]
      simp [latitude]
    have e1 : tangentAcceleration r h t 1 = r * (-Real.sin t) + r ^ 2 * (r * Real.sin t) := by
      simp only [tangentAcceleration, OMA.aux_f1, OMA.aux_d_sin, OMA.aux_d_cos]
      simp [latitude]
    have e2 : tangentAcceleration r h t 2 = r ^ 2 * h := by
      simp only [tangentAcceleration, OMA.aux_f2]
      simp [latitude]
    have hh2 : h ^ 2 = 1 - r ^ 2 := by linarith
    have key : sqNorm (tangentAcceleration r h t) = r ^ 2 * h ^ 2 := by
      simp only [sqNorm, e0, e1, e2]
      have hc2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith
      have : (r * (-Real.cos t) + r ^ 2 * (r * Real.cos t)) ^ 2
          + (r * (-Real.sin t) + r ^ 2 * (r * Real.sin t)) ^ 2 + (r ^ 2 * h) ^ 2
          = r ^ 2 * (r ^ 2 - 1) ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + r ^ 4 * h ^ 2 := by ring
      rw [this, hcs, hh2]
      ring
    rw [key]
    field_simp
