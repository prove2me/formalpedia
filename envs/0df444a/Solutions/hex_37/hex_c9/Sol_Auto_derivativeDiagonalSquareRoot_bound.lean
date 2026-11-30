-- Prove2me | solution 1 for Auto.derivativeDiagonalSquareRoot_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:06:32.842392+00:00
-- url     : https://prove2.me/submissions/b55e22f2-583b-4039-8c13-0b2dd2052214

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_22.hex_40.Thm_Auto_aux_twoBumpEstimate_two_two
public import Theorems.hex_61.hex_60.Thm_Auto_aux_diagonalScaleGeometry
public import Theorems.hex_5c.hex_9e.Thm_Auto_aux_diagonalScaleComparisons
public import Theorems.hex_51.hex_80.Thm_Auto_aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bound
public import Theorems.hex_9d.hex_a7.Thm_Auto_aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg
public import Theorems.hex_87.hex_1e.Thm_Auto_aux_derivativeDiagonalSquareRoot_derivativeConvolution_bound
public import Theorems.hex_5d.hex_ad.Thm_Auto_aux_derivativeDiagonalSquareRoot_hasDerivAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (_hN : 1 ≤ N) {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) (x : ℝ) :
    |deriv (diagonalSquareRoot t₀ t₁) x| ≤
      C_derivativeDiagonalSquareRoot N *
        (t₀⁻¹ * scaledBracketBump N t₀ x + t₁⁻¹ * scaledBracketBump 2 t₁ x) := by
  let sigma : ℝ := t₀ * (Real.sqrt 2)⁻¹
  let r : ℝ := Real.sqrt (t₁ ^ 2 - t₀ ^ 2)
  obtain ⟨hsigma, hsigma_r, _hr_le, _ht₀_sigma, ht₁_r⟩ :=
    aux_diagonalScaleGeometry ht hscale
  have ht₀ : 0 < t₀ := by linarith
  have ht₁ : 0 < t₁ := by linarith
  have hr : 0 < r := by
    dsimp [r]
    apply Real.sqrt_pos.2
    calc
      t₁ ^ 2 - t₀ ^ 2 = (t₁ - t₀) * (t₁ + t₀) := by ring
      _ > 0 := mul_pos (by linarith) (by linarith)
  have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hroot_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hroot_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    nlinarith [hroot_sq]
  have hgauss := aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bound
    sigma x hsigma N
  have hconv := aux_derivativeDiagonalSquareRoot_derivativeConvolution_bound
    sigma r x hsigma hr hsigma_r
  have hderiv := aux_derivativeDiagonalSquareRoot_hasDerivAt ht hscale x
  have hmain : |deriv (diagonalSquareRoot t₀ t₁) x| ≤
      C_gaussianBumpDecay 1 N *
          (sigma⁻¹ * scaledBracketBump N sigma x) +
        (C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2) *
          (r⁻¹ * scaledBracketBump 2 r x) := by
    rw [hderiv.deriv]
    refine (show |deriv (gaussianRescale sigma) x -
        ∫ y : ℝ, gaussianRescale sigma y *
          deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)| ≤
        |deriv (gaussianRescale sigma) x| +
          |∫ y : ℝ, gaussianRescale sigma y *
            deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)| by
      simpa using (abs_sub_le (deriv (gaussianRescale sigma) x) 0
        (∫ y : ℝ, gaussianRescale sigma y *
          deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)))).trans ?_
    calc
      |deriv (gaussianRescale sigma) x| +
          |∫ y : ℝ, gaussianRescale sigma y *
            deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)| ≤
          sigma⁻¹ * C_gaussianBumpDecay 1 N * scaledBracketBump N sigma x +
            C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2 *
              r⁻¹ * scaledBracketBump 2 r x :=
        add_le_add hgauss hconv
      _ = C_gaussianBumpDecay 1 N *
          (sigma⁻¹ * scaledBracketBump N sigma x) +
          (C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2) *
            (r⁻¹ * scaledBracketBump 2 r x) := by ring
  obtain ⟨hsigma_scale, hr_scale⟩ := aux_diagonalScaleComparisons N ht hscale
  have hsigma_inv : sigma⁻¹ = Real.sqrt 2 * t₀⁻¹ := by
    dsimp [sigma]
    field_simp [ne_of_gt ht₀, ne_of_gt hroot]
  have hr_ratio : t₁ / r ≤ Real.sqrt 2 := by
    apply (div_le_iff₀ hr).2
    simpa [mul_comm] using ht₁_r
  have hr_inv : r⁻¹ ≤ Real.sqrt 2 * t₁⁻¹ := by
    calc
      r⁻¹ = (t₁ / r) * t₁⁻¹ := by field_simp [ne_of_gt hr, ne_of_gt ht₁]
      _ ≤ Real.sqrt 2 * t₁⁻¹ :=
        mul_le_mul_of_nonneg_right hr_ratio (inv_nonneg.mpr ht₁.le)
  have hsigma_term : sigma⁻¹ * scaledBracketBump N sigma x ≤
      2 * (t₀⁻¹ * scaledBracketBump N t₀ x) := by
    rw [hsigma_inv]
    calc
      (Real.sqrt 2 * t₀⁻¹) * scaledBracketBump N sigma x ≤
          (Real.sqrt 2 * t₀⁻¹) *
            (Real.sqrt 2 * scaledBracketBump N t₀ x) :=
        mul_le_mul_of_nonneg_left hsigma_scale
          (mul_nonneg hroot.le (inv_nonneg.mpr ht₀.le))
      _ = 2 * (t₀⁻¹ * scaledBracketBump N t₀ x) := by
        calc
          (Real.sqrt 2 * t₀⁻¹) * (Real.sqrt 2 * scaledBracketBump N t₀ x) =
              (Real.sqrt 2 * Real.sqrt 2) *
                (t₀⁻¹ * scaledBracketBump N t₀ x) := by ring
          _ = 2 * (t₀⁻¹ * scaledBracketBump N t₀ x) := by rw [hroot_mul]
  have hbb_r : 0 ≤ scaledBracketBump 2 r x := by
    unfold scaledBracketBump
    exact mul_nonneg (inv_nonneg.mpr hr.le)
      (pow_nonneg (inv_nonneg.mpr (by positivity)) _)
  have hr_term : r⁻¹ * scaledBracketBump 2 r x ≤
      2 * (t₁⁻¹ * scaledBracketBump 2 t₁ x) := by
    calc
      r⁻¹ * scaledBracketBump 2 r x ≤
          (Real.sqrt 2 * t₁⁻¹) * scaledBracketBump 2 r x :=
        mul_le_mul_of_nonneg_right hr_inv hbb_r
      _ ≤ (Real.sqrt 2 * t₁⁻¹) *
          (Real.sqrt 2 * scaledBracketBump 2 t₁ x) :=
        mul_le_mul_of_nonneg_left hr_scale
          (mul_nonneg hroot.le (inv_nonneg.mpr ht₁.le))
      _ = 2 * (t₁⁻¹ * scaledBracketBump 2 t₁ x) := by
        calc
          (Real.sqrt 2 * t₁⁻¹) * (Real.sqrt 2 * scaledBracketBump 2 t₁ x) =
              (Real.sqrt 2 * Real.sqrt 2) *
                (t₁⁻¹ * scaledBracketBump 2 t₁ x) := by ring
          _ = 2 * (t₁⁻¹ * scaledBracketBump 2 t₁ x) := by rw [hroot_mul]
  have hA : 0 ≤ C_gaussianBumpDecay 1 N :=
    aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg 1 N
  have hB : 0 ≤ C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
      C_twoBumpEstimate 2 2 := by
    apply mul_nonneg
    · exact mul_nonneg
        (aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg 0 2)
        (aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg 1 2)
    · rw [aux_twoBumpEstimate_two_two]
      norm_num
  have hu : 0 ≤ t₀⁻¹ * scaledBracketBump N t₀ x := by
    unfold scaledBracketBump
    apply mul_nonneg (inv_nonneg.mpr ht₀.le)
    exact mul_nonneg (inv_nonneg.mpr ht₀.le)
      (pow_nonneg (inv_nonneg.mpr (by positivity)) _)
  have hv : 0 ≤ t₁⁻¹ * scaledBracketBump 2 t₁ x := by
    unfold scaledBracketBump
    apply mul_nonneg (inv_nonneg.mpr ht₁.le)
    exact mul_nonneg (inv_nonneg.mpr ht₁.le)
      (pow_nonneg (inv_nonneg.mpr (by positivity)) _)
  calc
    |deriv (diagonalSquareRoot t₀ t₁) x| ≤
        C_gaussianBumpDecay 1 N * (sigma⁻¹ * scaledBracketBump N sigma x) +
          (C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2) *
            (r⁻¹ * scaledBracketBump 2 r x) := hmain
    _ ≤ C_gaussianBumpDecay 1 N * (2 * (t₀⁻¹ * scaledBracketBump N t₀ x)) +
          (C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2) *
            (2 * (t₁⁻¹ * scaledBracketBump 2 t₁ x)) :=
      add_le_add (mul_le_mul_of_nonneg_left hsigma_term hA)
        (mul_le_mul_of_nonneg_left hr_term hB)
    _ ≤ max (C_gaussianBumpDecay 1 N)
          (C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2) *
            (2 * (t₀⁻¹ * scaledBracketBump N t₀ x)) +
          max (C_gaussianBumpDecay 1 N)
          (C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2) *
            (2 * (t₁⁻¹ * scaledBracketBump 2 t₁ x)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = C_derivativeDiagonalSquareRoot N *
        (t₀⁻¹ * scaledBracketBump N t₀ x + t₁⁻¹ * scaledBracketBump 2 t₁ x) := by
      rw [C_derivativeDiagonalSquareRoot]
      ring
end Auto
