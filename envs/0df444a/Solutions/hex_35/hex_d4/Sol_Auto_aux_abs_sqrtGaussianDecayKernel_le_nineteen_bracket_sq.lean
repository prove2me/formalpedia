-- Prove2me | solution 1 for Auto.aux_abs_sqrtGaussianDecayKernel_le_nineteen_bracket_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:15:44.553971+00:00
-- url     : https://prove2.me/submissions/86b11bb6-1121-4596-959b-79cfc2670bbf

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Theorems.hex_58.hex_b4.Thm_Auto_aux_sqrtGaussianKernel_eq_inverseFourier_auxiliaryFunctionB_add_scaledPoisson
public import Theorems.hex_98.hex_e2.Thm_Auto_aux_norm_inverseFourier_auxiliaryFunctionB_le_seventeen_bracket_sq
public import Theorems.hex_bc.hex_55.Thm_Auto_aux_scaledPoissonKernel_le_three_halves_bracket_sq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real RealInnerProductSpace Topology
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    |aux_sqrtGaussianDecayKernel x| ≤ 19 * bracketBump x ^ 2 := by
  have hPoisson_nonneg (y : ℝ) : 0 ≤ aux_scaledPoissonKernel y := by
    unfold aux_scaledPoissonKernel poissonKernel
    positivity
  unfold aux_sqrtGaussianDecayKernel
  rw [aux_sqrtGaussianKernel_eq_inverseFourier_auxiliaryFunctionB_add_scaledPoisson]
  calc
    |(FourierTransformInv.fourierInv (fun ξ : ℝ => (auxiliaryFunctionB ξ : ℂ)) x +
        (aux_scaledPoissonKernel x : ℂ)).re| ≤
        ‖FourierTransformInv.fourierInv (fun ξ : ℝ => (auxiliaryFunctionB ξ : ℂ)) x +
          (aux_scaledPoissonKernel x : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖FourierTransformInv.fourierInv (fun ξ : ℝ => (auxiliaryFunctionB ξ : ℂ)) x‖ +
          ‖(aux_scaledPoissonKernel x : ℂ)‖ := norm_add_le _ _
    _ = ‖FourierTransformInv.fourierInv (fun ξ : ℝ => (auxiliaryFunctionB ξ : ℂ)) x‖ +
          aux_scaledPoissonKernel x := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hPoisson_nonneg x)]
    _ ≤ 17 * bracketBump x ^ 2 + (3 / 2 : ℝ) * bracketBump x ^ 2 :=
      add_le_add (aux_norm_inverseFourier_auxiliaryFunctionB_le_seventeen_bracket_sq x)
        (aux_scaledPoissonKernel_le_three_halves_bracket_sq x)
    _ ≤ 19 * bracketBump x ^ 2 := by
      nlinarith [sq_nonneg (bracketBump x)]
end Auto
