-- Prove2me | Definitions.hex_88.hex_9d.Def_CVQKD_Parallel_Probability_GaussianQuadratic
-- name    : CVQKD_Parallel_Probability_GaussianQuadratic
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:56.825255+00:00
-- url     : https://prove2.me/theorems/889d105e-4361-59cf-a06f-2cedb5a4aee4
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / GaussianQuadratic
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.GaussianQuadratic` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact two-coordinate quadratic Gaussian integral in ordinary complex volume. This is scalar integration infrastructure, with no Gaussian observation premise. Specifically, it provides `integrable_quadraticGaussian`, `integral_quadraticGaussian`, `integral_quadraticGaussian_first`, `quadraticGaussian`, `quadraticGaussian_split` (5 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.GaussianQuadratic` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/GaussianQuadratic.lean#L12-L66

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact two-coordinate quadratic Gaussian integral in ordinary complex volume.
This is scalar integration infrastructure, with no Gaussian observation premise. -/
noncomputable section
open scoped ComplexConjugate
open MeasureTheory
namespace CVQKD.Parallel.Probability
open CVQKD.Components

/-- A real positive quadratic-exponential kernel. -/
def quadraticGaussian (A B : ℝ) (h : ℂ) (x y : ℂ) : ℝ :=
  Real.exp (-A * ‖x‖ ^ 2 - B * ‖y‖ ^ 2 + 2 * (conj x * h * y).re)

 theorem quadraticGaussian_split (A B : ℝ) (h x y : ℂ) :
    quadraticGaussian A B h x y = Real.exp (-B * ‖y‖ ^ 2) *
      Real.exp (-A * ‖x‖ ^ 2 + 2 * (conj x * (h * y)).re) := by
  rw [quadraticGaussian, ← Real.exp_add]
  congr 1
  rw [mul_assoc]
  ring

/-- Exact integral of the first coordinate before Fubini is used. -/
theorem integral_quadraticGaussian_first {A : ℝ} (hA : 0 < A) (B : ℝ) (h y : ℂ) :
    (∫ x : ℂ, quadraticGaussian A B h x y) =
      (Real.pi / A) * Real.exp (-(B - ‖h‖ ^ 2 / A) * ‖y‖ ^ 2) := by
  simp_rw [quadraticGaussian_split]
  rw [integral_const_mul, integral_realGaussian hA]
  simp only [norm_mul, mul_pow]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Absolute integrability follows from the positive Schur complement. -/
theorem integrable_quadraticGaussian {A B : ℝ} (h : ℂ)
    (hA : 0 < A) (hB : 0 < B - ‖h‖ ^ 2 / A) :
    Integrable (fun p : ℂ × ℂ => quadraticGaussian A B h p.1 p.2) := by
  rw [Measure.volume_eq_prod]
  have hc : Continuous (fun p : ℂ × ℂ => quadraticGaussian A B h p.1 p.2) := by
    unfold quadraticGaussian
    fun_prop
  apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun y => by
      simp_rw [quadraticGaussian_split]
      exact (integrable_realGaussian hA (h * y)).const_mul _)
  · have hn (x y : ℂ) : ‖quadraticGaussian A B h x y‖ =
        quadraticGaussian A B h x y := Real.norm_of_nonneg (Real.exp_nonneg _)
    simp_rw [hn, integral_quadraticGaussian_first hA]
    have hi := (integrable_realGaussian hB (0 : ℂ)).const_mul (Real.pi / A)
    simpa only [mul_zero, Complex.zero_re, add_zero] using hi

/-- Exact full quadratic Gaussian integral; both measures are literal volume. -/
theorem integral_quadraticGaussian {A B : ℝ} (h : ℂ)
    (hA : 0 < A) (hB : 0 < B - ‖h‖ ^ 2 / A) :
    (∫ p : ℂ × ℂ, quadraticGaussian A B h p.1 p.2) =
      (Real.pi / A) * (Real.pi / (B - ‖h‖ ^ 2 / A)) := by
  rw [Measure.volume_eq_prod]
  rw [integral_prod_symm _ (by
    simpa only [Measure.volume_eq_prod] using integrable_quadraticGaussian h hA hB)]
  simp_rw [integral_quadraticGaussian_first hA]
  rw [integral_const_mul]
  have hi := integral_realGaussian hB (0 : ℂ)
  simpa only [mul_zero, Complex.zero_re, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, Real.exp_zero, mul_one] using congrArg (fun q => (Real.pi / A) * q) hi

end CVQKD.Parallel.Probability


