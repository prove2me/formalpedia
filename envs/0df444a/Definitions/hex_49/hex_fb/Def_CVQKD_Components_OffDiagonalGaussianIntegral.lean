-- Prove2me | Definitions.hex_49.hex_fb.Def_CVQKD_Components_OffDiagonalGaussianIntegral
-- name    : CVQKD_Components_OffDiagonalGaussianIntegral
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:04:36.485762+00:00
-- url     : https://prove2.me/theorems/49fbcdb5-223f-5eac-9ed7-d4dbaf2039d4
-- title:
--   CVQKD definitions for Components / OffDiagonalGaussianIntegral
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OffDiagonalGaussianIntegral` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The sufficient-domain off-diagonal two-mode complex Gaussian integral. Absolute integrability is proved from the existing positive Gaussian majorant before Fubini. No conjugacy of the four sources, or nonzero ratio, is required. Specifically, it provides `integrable_twoModeGaussian_offDiagonal`, `integral_twoModeGaussian_offDiagonal`, `twoModeGaussianOffDiagonal`, `twoModeGaussianOffDiagonal_norm`, `integral_twoModeGaussianOffDiagonal_right`, `offDiagonal_final_exponent`, `offDiagonal_right_exponent`, `twoModeGaussianOffDiagonal_split_right` (8 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OffDiagonalGaussianIntegral` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OffDiagonalGaussianIntegral.lean#L11-L122

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Definitions.hex_62.hex_7a.Def_CVQKD_Components_TwoModeGaussianIntegral

/-! The sufficient-domain off-diagonal two-mode complex Gaussian integral.
Absolute integrability is proved from the existing positive Gaussian majorant
before Fubini. No conjugacy of the four sources, or nonzero ratio, is required. -/
noncomputable section
open scoped ComplexConjugate
open MeasureTheory
namespace CVQKD.Components

def twoModeGaussianOffDiagonal (q : ℝ) (h u₁ u₂ v₁ v₂ z w : ℂ) : ℂ :=
  Complex.exp (-(‖z‖ : ℂ) ^ 2 - (‖w‖ : ℂ) ^ 2 +
    (q : ℂ) * conj h * z * w + h * conj z * conj w +
    u₁ * z + u₂ * w + v₁ * conj z + v₂ * conj w)

theorem twoModeGaussianOffDiagonal_norm (q : ℝ) (h u₁ u₂ v₁ v₂ z w : ℂ) :
    ‖twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ z w‖ =
      twoModeGaussian ((conj u₁ + v₁) / 2) ((conj u₂ + v₂) / 2)
        (((1 + q) / 2 : ℝ) * h) z w := by
  rw [twoModeGaussianOffDiagonal, Complex.norm_exp, twoModeGaussian]
  congr 1
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_im]
  ring

theorem integrable_twoModeGaussian_offDiagonal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {h : ℂ} (hh : ‖h‖ < 1) (u₁ u₂ v₁ v₂ : ℂ) :
    Integrable (fun p : ℂ × ℂ => twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ p.1 p.2) := by
  have hc : ‖(((1 + q) / 2 : ℝ) : ℂ) * h‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg h) (by linarith)).trans_lt hh
  have hc2 : ‖(((1 + q) / 2 : ℝ) : ℂ) * h‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg ((((1 + q) / 2 : ℝ) : ℂ) * h)]
  apply (integrable_twoModeGaussian ((conj u₁ + v₁) / 2) ((conj u₂ + v₂) / 2) hc2).mono'
  · have hcont : Continuous (fun p : ℂ × ℂ =>
        twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ p.1 p.2) := by
      unfold twoModeGaussianOffDiagonal
      fun_prop
    exact hcont.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p =>
      (twoModeGaussianOffDiagonal_norm q h u₁ u₂ v₁ v₂ p.1 p.2).le

 theorem twoModeGaussianOffDiagonal_split_right (q : ℝ) (h u₁ u₂ v₁ v₂ z w : ℂ) :
    twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ z w =
      Complex.exp (-(‖z‖ : ℂ) ^ 2 + u₁ * z + v₁ * conj z) *
        Complex.exp (-(1 : ℂ) * (‖w‖ : ℂ) ^ 2 +
          (u₂ + (q : ℂ) * conj h * z) * w + (v₂ + h * conj z) * conj w) := by
  rw [twoModeGaussianOffDiagonal, ← Complex.exp_add]
  congr 1
  ring

 theorem offDiagonal_right_exponent (q : ℝ) (h u₁ u₂ v₁ v₂ z : ℂ) :
    -(‖z‖ : ℂ) ^ 2 + u₁ * z + v₁ * conj z +
      (u₂ + (q : ℂ) * conj h * z) * (v₂ + h * conj z) =
    u₂ * v₂ + (-((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 +
      (u₁ + (q : ℂ) * conj h * v₂) * z + (v₁ + h * u₂) * conj z) := by
  simp only [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

 theorem integral_twoModeGaussianOffDiagonal_right
    (q : ℝ) (h u₁ u₂ v₁ v₂ z : ℂ) :
    (∫ w : ℂ, twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ z w) =
      ((Real.pi : ℂ) * Complex.exp (u₂ * v₂)) *
        Complex.exp (-((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 +
          (u₁ + (q : ℂ) * conj h * v₂) * z + (v₁ + h * u₂) * conj z) := by
  simp_rw [twoModeGaussianOffDiagonal_split_right]
  have hi := integral_complexGaussian (s := 1) (by norm_num)
    (u₂ + (q : ℂ) * conj h * z) (v₂ + h * conj z)
  simp only [Complex.ofReal_one, div_one] at hi
  rw [integral_const_mul, hi]
  calc
    _ = (Real.pi : ℂ) * Complex.exp (-(‖z‖ : ℂ) ^ 2 + u₁ * z + v₁ * conj z +
        (u₂ + (q : ℂ) * conj h * z) * (v₂ + h * conj z)) := by
      simp only [Complex.exp_add]
      ring
    _ = _ := by rw [offDiagonal_right_exponent, Complex.exp_add]; ring

 theorem offDiagonal_final_exponent (q : ℝ) (h u₁ u₂ v₁ v₂ : ℂ)
    (hH : (1 - q * ‖h‖ ^ 2 : ℝ) ≠ 0) :
    u₂ * v₂ + (u₁ + (q : ℂ) * conj h * v₂) * (v₁ + h * u₂) /
      ((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ) =
    (u₁ * v₁ + u₂ * v₂ + h * u₁ * u₂ + (q : ℂ) * conj h * v₁ * v₂) /
      ((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ) := by
  have hHC : ((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH
  apply (eq_div_iff hHC).mpr
  rw [add_mul, div_mul_cancel₀ _ hHC]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]
  have hh : h * conj h = (‖h‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  linear_combination (q : ℂ) * u₂ * v₂ * hh

/-- Exact off-diagonal Gaussian identity on a sufficient absolute-convergence
domain. The measure is ordinary volume on the two full complex planes. -/
theorem integral_twoModeGaussian_offDiagonal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {h : ℂ} (hh : ‖h‖ < 1) (u₁ u₂ v₁ v₂ : ℂ) :
    (∫ p : ℂ × ℂ, twoModeGaussianOffDiagonal q h u₁ u₂ v₁ v₂ p.1 p.2) =
      ((Real.pi ^ 2 / (1 - q * ‖h‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp ((u₁ * v₁ + u₂ * v₂ + h * u₁ * u₂ +
          (q : ℂ) * conj h * v₁ * v₂) / ((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ)) := by
  have hh2 : ‖h‖ ^ 2 < 1 := by nlinarith [norm_nonneg h]
  have hH : 0 < 1 - q * ‖h‖ ^ 2 := by
    have hle := mul_le_of_le_one_left (sq_nonneg ‖h‖) hq1
    linarith
  have hi := integrable_twoModeGaussian_offDiagonal hq0 hq1 hh u₁ u₂ v₁ v₂
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_twoModeGaussianOffDiagonal_right]
  rw [integral_const_mul, integral_complexGaussian hH]
  calc
    _ = ((Real.pi ^ 2 / (1 - q * ‖h‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (u₂ * v₂ + (u₁ + (q : ℂ) * conj h * v₂) * (v₁ + h * u₂) /
          ((1 - q * ‖h‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.exp_add]
      push_cast
      ring
    _ = _ := by rw [offDiagonal_final_exponent q h u₁ u₂ v₁ v₂ hH.ne']

end CVQKD.Components


