-- Prove2me | Definitions.hex_21.hex_a2.Def_CVQKD_Heterodyne_GaussianMoments
-- name    : CVQKD_Heterodyne_GaussianMoments
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:08.951731+00:00
-- url     : https://prove2.me/theorems/21a26a47-9bd9-5200-9ab4-2a431723104c
-- title:
--   CVQKD definitions for Heterodyne / GaussianMoments
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Heterodyne.GaussianMoments` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. # Optical Gaussian moments for ordinary complex Lebesgue volume These are moments of the scalar Gaussian used by the ordinary optical coherent states. The reference measure is `volume` on `ℂ`, hence the diagonal moment is `π * p!`; no probability normalization or invariant-matrix measure is implicit. Specifically, it provides `continuous_gaussianMonomial`, `gaussianMonomial`, `gaussianMonomial_diagonal`, `gaussianMonomial_phase`, `integrable_gaussianMonomial`, `integral_gaussianMonomial`, `integral_gaussianMonomial_diagonal`, `integral_gaussianMonomial_offDiagonal`, `norm_gaussianMonomial`, `complexPhaseIsometry` (10 declarations in total).
--
--   Mathematically, these definitions belong to the continuous heterodyne measurement operators, Gaussian kernels, and moment identities layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Heterodyne.GaussianMoments` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/GaussianMoments.lean#L18-L105

import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Optical Gaussian moments for ordinary complex Lebesgue volume

These are moments of the scalar Gaussian used by the ordinary optical coherent
states. The reference measure is `volume` on `ℂ`, hence the diagonal moment is
`π * p!`; no probability normalization or invariant-matrix measure is implicit.
-/

noncomputable section
open scoped ComplexConjugate
open MeasureTheory

namespace CVQKD.Heterodyne

/-- The unnormalized complex Gaussian monomial moment integrand. -/
def gaussianMonomial (p q : ℕ) (z : ℂ) : ℂ :=
  (Real.exp (-‖z‖ ^ 2) : ℂ) * conj z ^ p * z ^ q

theorem continuous_gaussianMonomial (p q : ℕ) : Continuous (gaussianMonomial p q) := by
  unfold gaussianMonomial
  fun_prop

theorem norm_gaussianMonomial (p q : ℕ) (z : ℂ) :
    ‖gaussianMonomial p q z‖ = ‖z‖ ^ (p + q) * Real.exp (-‖z‖ ^ 2) := by
  simp only [gaussianMonomial, norm_mul, norm_pow, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), pow_add]
  ring

theorem integrable_gaussianMonomial (p q : ℕ) : Integrable (gaussianMonomial p q) := by
  apply (integrable_norm_iff (continuous_gaussianMonomial p q).aestronglyMeasurable).mp
  simp_rw [norm_gaussianMonomial]
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := (p + q : ℕ))
    (by norm_num) (lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 0) (Nat.cast_nonneg _))
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  apply Integrable.of_integral_ne_zero
  rw [h]
  exact ne_of_gt (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))

 def complexPhaseIsometry (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ ℂ u
    (by intro h; simp [h] at hu)).restrictScalars ℝ
  norm_map' z := by simp [hu]

theorem gaussianMonomial_phase (p q : ℕ) (u z : ℂ) (hu : ‖u‖ = 1) :
    gaussianMonomial p q (u * z) =
      (conj u ^ p * u ^ q) * gaussianMonomial p q z := by
  simp only [gaussianMonomial, norm_mul, hu, one_mul, map_mul, mul_pow]
  ring

theorem integral_gaussianMonomial_offDiagonal (p q : ℕ) (hpq : p ≠ q) :
    (∫ z, gaussianMonomial p q z) = 0 := by
  let I : ℂ := ∫ z, gaussianMonomial p q z
  have hi (u : ℂ) (hu : ‖u‖ = 1) : (conj u ^ p * u ^ q) * I = I := by
    have h := (complexPhaseIsometry u hu).measurePreserving.integral_comp
      (complexPhaseIsometry u hu).toHomeomorph.measurableEmbedding
      (gaussianMonomial p q)
    change (∫ z, gaussianMonomial p q (u * z)) = I at h
    simp_rw [gaussianMonomial_phase p q u _ hu] at h
    simpa only [integral_const_mul, I] using h
  have hav : Real.circleAverage (fun u : ℂ => conj u ^ p * u ^ q * I) 0 1 = I := by
    calc
      _ = Real.circleAverage (fun _ : ℂ => I) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro u hu
        exact hi u (by simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hu)
      _ = I := Real.circleAverage_const I 0 1
  have hmul : Real.circleAverage (fun u : ℂ => conj u ^ p * u ^ q * I) 0 1 =
      Real.circleAverage (fun u : ℂ => conj u ^ p * u ^ q) 0 1 * I := by
    simp only [Real.circleAverage_def, intervalIntegral.integral_mul_const, smul_mul_assoc]
  rw [CVQKD.Resolution.circleAverage_conj_pow_mul_pow, if_neg hpq, zero_mul] at hmul
  exact hav.symm.trans hmul

theorem gaussianMonomial_diagonal (p : ℕ) (z : ℂ) :
    gaussianMonomial p p z = (‖z‖ ^ (2 * p) * Real.exp (-‖z‖ ^ 2) : ℝ) := by
  rw [gaussianMonomial, mul_assoc, ← mul_pow, mul_comm (conj z), Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rw [pow_mul]
  ring

theorem integral_gaussianMonomial_diagonal (p : ℕ) :
    (∫ z, gaussianMonomial p p z) = (Real.pi : ℂ) * (p.factorial : ℂ) := by
  simp_rw [gaussianMonomial_diagonal]
  rw [integral_complex_ofReal]
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * p : ℕ))
    (by norm_num) (lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 0) (Nat.cast_nonneg _))
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [h]
  have harg : (((2 * p : ℕ) : ℝ) + 2) / 2 = (p : ℝ) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_nat_eq_factorial]
  push_cast
  ring

/-- Orthogonality with its exact ordinary-Lebesgue normalization. -/
theorem integral_gaussianMonomial (p q : ℕ) :
    (∫ z, gaussianMonomial p q z) =
      if p = q then (Real.pi : ℂ) * (p.factorial : ℂ) else 0 := by
  by_cases h : p = q
  · subst q
    simpa using integral_gaussianMonomial_diagonal p
  · rw [if_neg h]
    exact integral_gaussianMonomial_offDiagonal p q h

end CVQKD.Heterodyne


