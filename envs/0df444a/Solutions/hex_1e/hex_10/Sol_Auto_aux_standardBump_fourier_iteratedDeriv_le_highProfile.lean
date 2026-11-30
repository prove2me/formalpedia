-- Prove2me | solution 1 for Auto.aux_standardBump_fourier_iteratedDeriv_le_highProfile
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:14:03.135781+00:00
-- url     : https://prove2.me/submissions/1d79907e-56e1-4c1e-b1b7-60075080dadc

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5f.hex_19.Thm_Auto_aux_standardBump_aestronglyMeasurable
public import Theorems.hex_20.hex_98.Thm_Auto_aux_norm_iteratedDeriv_fourier_le_moment
public import Theorems.hex_d9.hex_57.Thm_Auto_aux_standardBump_weighted_norm_integrable
public import Theorems.hex_5e.hex_d3.Thm_Auto_aux_standardBump_weighted_norm_integral_le_highMomentMajorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (xi : ℝ) :
    ‖iteratedDeriv N
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) xi‖ ≤
      (2 : ℝ) ^ (N * (N + 1) / 2 + 5 * N + 6) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (standardBump x : ℂ)) volume :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
      aux_standardBump_aestronglyMeasurable
  have hmoment : ∀ j : ℕ, j ≤ N →
      Integrable (fun x : ℝ => |x| ^ j * ‖(standardBump x : ℂ)‖) := by
    intro j _
    exact aux_standardBump_weighted_norm_integrable j
  let A : ℝ := 3 * (2 : ℝ) ^ (N * (N + 1) / 2 + 2 * (N + 1))
  have hint := aux_standardBump_weighted_norm_integral_le_highMomentMajorant N
  change ∫ x : ℝ, |x| ^ N * ‖(standardBump x : ℂ)‖ ≤ A * Real.pi at hint
  have hpi : 2 * Real.pi ≤ (2 : ℝ) ^ 3 := by
    norm_num
    linarith [Real.pi_lt_four]
  have hpi' : Real.pi ≤ (2 : ℝ) ^ 2 := by
    norm_num
    linarith [Real.pi_lt_four]
  have hthree : (3 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
  calc
    ‖iteratedDeriv N
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) xi‖ ≤
        (2 * Real.pi) ^ N * ∫ x : ℝ, |x| ^ N * ‖(standardBump x : ℂ)‖ :=
      aux_norm_iteratedDeriv_fourier_le_moment _ N hmeas hmoment xi
    _ ≤ ((2 : ℝ) ^ 3) ^ N * (A * Real.pi) := by gcongr
    _ ≤ ((2 : ℝ) ^ 3) ^ N *
        ((2 : ℝ) ^ 2 * (2 : ℝ) ^ (N * (N + 1) / 2 + 2 * (N + 1)) *
          (2 : ℝ) ^ 2) := by
      dsimp [A]
      gcongr
    _ = (2 : ℝ) ^ (N * (N + 1) / 2 + 5 * N + 6) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      ring
end Auto
