-- Prove2me | Definitions.hex_b9.hex_10.Def_CVQKD_Parallel_Probability_GaussianMGF
-- name    : CVQKD_Parallel_Probability_GaussianMGF
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:09.171555+00:00
-- url     : https://prove2.me/theorems/b910d004-dacf-5f92-88cf-b7a68fc04639
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / GaussianMGF
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.GaussianMGF` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact exponential moments of a linear form in an explicitly factored pair of complex Gaussian densities. Independence here is derived from the literal density product, not asserted for actual records. Specifically, it provides `independentVariance`, `integrable_scalarPairMGF`, `integral_scalarPairMGF`, `scalarPairMGF`, `firstPrecision_pos`, `norm_add_mul_sq`, `one_sub_mul_pos`, `pair_schur_eq`, `pair_schur_pos`, `scalarPairMGF_quadratic` (10 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.GaussianMGF` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/GaussianMGF.lean#L13-L105

import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_4e.hex_0b.Def_CVQKD_Components_ClassicalGaussian_GaussExt
import Definitions.hex_88.hex_9d.Def_CVQKD_Parallel_Probability_GaussianQuadratic

/-! Exact exponential moments of a linear form in an explicitly factored
pair of complex Gaussian densities. Independence here is derived from the
literal density product, not asserted for actual records. -/
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace CVQKD.Parallel.Probability
open CVQKD.Components CVQKD.VirtualSymmetry

/-- Variance of `U + b V` for the explicitly factored scalar density. -/
def independentVariance (s r : ℝ) (b : ℂ) : ℝ := s + ‖b‖ ^ 2 * r

/-- The exponential weight includes the exact normalized scalar densities. -/
def scalarPairMGF (s r : ℝ) (b : ℂ) (t : ℝ) (x y : ℂ) : ℝ :=
  Real.exp (t * ‖x + b * y‖ ^ 2) * scalarGaussianDensity s x *
    scalarGaussianDensity r y

 theorem norm_add_mul_sq (x b y : ℂ) :
    ‖x + b * y‖ ^ 2 = ‖x‖ ^ 2 + ‖b‖ ^ 2 * ‖y‖ ^ 2 +
      2 * (conj x * b * y).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

 theorem scalarPairMGF_quadratic (s r : ℝ) (b : ℂ) (t : ℝ) (x y : ℂ) :
    scalarPairMGF s r b t x y = ((Real.pi * s)⁻¹ * (Real.pi * r)⁻¹) *
      quadraticGaussian (s⁻¹ - t) (r⁻¹ - t * ‖b‖ ^ 2) ((t : ℂ) * b) x y := by
  simp only [scalarPairMGF, scalarGaussianDensity, quadraticGaussian]
  rw [norm_add_mul_sq]
  have he : t * (‖x‖ ^ 2 + ‖b‖ ^ 2 * ‖y‖ ^ 2 + 2 * (conj x * b * y).re) +
      (-‖x‖ ^ 2 / s) + (-‖y‖ ^ 2 / r) =
      -(s⁻¹ - t) * ‖x‖ ^ 2 - (r⁻¹ - t * ‖b‖ ^ 2) * ‖y‖ ^ 2 +
        2 * (conj x * ((t : ℂ) * b) * y).re := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [← he, Real.exp_add, Real.exp_add]
  ring

 theorem one_sub_mul_pos {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (b : ℂ) {t : ℝ} (ht : t * independentVariance s r b < 1) : 0 < 1 - t * s := by
  by_cases ht0 : t ≤ 0
  · have : t * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht0 hs.le
    linarith
  · have hb : 0 ≤ t * (‖b‖ ^ 2 * r) :=
      mul_nonneg (le_of_not_ge ht0) (mul_nonneg (sq_nonneg _) hr.le)
    unfold independentVariance at ht
    nlinarith

 theorem firstPrecision_pos {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (b : ℂ) {t : ℝ} (ht : t * independentVariance s r b < 1) : 0 < s⁻¹ - t := by
  have h := one_sub_mul_pos hs hr b ht
  have he : s⁻¹ - t = (1 - t * s) / s := by field_simp
  rw [he]
  exact div_pos h hs

 theorem pair_schur_eq {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (b : ℂ) {t : ℝ} (ht : t * independentVariance s r b < 1) :
    r⁻¹ - t * ‖b‖ ^ 2 - ‖(t : ℂ) * b‖ ^ 2 / (s⁻¹ - t) =
      (1 - t * independentVariance s r b) / (r * (1 - t * s)) := by
  have hst := ne_of_gt (firstPrecision_pos hs hr b ht)
  have hst' := ne_of_gt (one_sub_mul_pos hs hr b ht)
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    independentVariance]
  field_simp
  ring

 theorem pair_schur_pos {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (b : ℂ) {t : ℝ} (ht : t * independentVariance s r b < 1) :
    0 < r⁻¹ - t * ‖b‖ ^ 2 - ‖(t : ℂ) * b‖ ^ 2 / (s⁻¹ - t) := by
  rw [pair_schur_eq hs hr b ht]
  exact div_pos (sub_pos.mpr ht) (mul_pos hr (one_sub_mul_pos hs hr b ht))

/-- The full exponential weight is integrable on the exact MGF domain. -/
theorem integrable_scalarPairMGF {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (b : ℂ) {t : ℝ} (ht : t * independentVariance s r b < 1) :
    Integrable (fun p : ℂ × ℂ => scalarPairMGF s r b t p.1 p.2) := by
  simp_rw [scalarPairMGF_quadratic]
  exact (integrable_quadraticGaussian ((t : ℂ) * b)
    (firstPrecision_pos hs hr b ht) (pair_schur_pos hs hr b ht)).const_mul _

/-- Exact scalar MGF, proved by integrating the literal product density. -/
theorem integral_scalarPairMGF {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (b : ℂ) {t : ℝ} (ht : t * independentVariance s r b < 1) :
    (∫ p : ℂ × ℂ, scalarPairMGF s r b t p.1 p.2) =
      (1 - t * independentVariance s r b)⁻¹ := by
  simp_rw [scalarPairMGF_quadratic]
  rw [integral_const_mul, integral_quadraticGaussian ((t : ℂ) * b)
    (firstPrecision_pos hs hr b ht) (pair_schur_pos hs hr b ht), pair_schur_eq hs hr b ht]
  have hs0 := ne_of_gt hs
  have hr0 := ne_of_gt hr
  have hst := ne_of_gt (firstPrecision_pos hs hr b ht)
  have hst' := ne_of_gt (one_sub_mul_pos hs hr b ht)
  have ht0 := ne_of_gt (sub_pos.mpr ht)
  have haeq : s⁻¹ - t = (1 - t * s) / s := by field_simp
  rw [haeq]
  have hstalt : 1 - s * t ≠ 0 := by simpa only [mul_comm] using hst'
  field_simp

end CVQKD.Parallel.Probability


