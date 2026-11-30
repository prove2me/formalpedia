-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_rhoScale_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:32.482609+00:00
-- url     : https://prove2.me/submissions/5530ad91-5f51-451f-981d-9c56d460a33c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_13.hex_ad.Thm_Auto_aux_sqrtGaussianDecayKernel_deriv_bound
public import Theorems.hex_6b.hex_a6.Thm_Auto_aux_diagonalSquareRoot_rhoScale_hasDerivAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {r x : ℝ} (hr : 0 < r) :
    |deriv (aux_diagonalSquareRoot_rhoScale r) x| ≤
      C_gaussianBumpDecay 1 2 * r⁻¹ * scaledBracketBump 2 r x := by
  rw [(aux_diagonalSquareRoot_rhoScale_hasDerivAt r x hr).deriv]
  have hrinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  calc
    |r⁻¹ * deriv aux_sqrtGaussianDecayKernel (r⁻¹ * x) * r⁻¹| =
        r⁻¹ * r⁻¹ * |deriv aux_sqrtGaussianDecayKernel (r⁻¹ * x)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hrinv]
      ring
    _ ≤ r⁻¹ * r⁻¹ *
        (C_gaussianBumpDecay 1 2 * bracketBump (r⁻¹ * x) ^ 2) :=
      mul_le_mul_of_nonneg_left (aux_sqrtGaussianDecayKernel_deriv_bound _)
        (mul_nonneg hrinv hrinv)
    _ = C_gaussianBumpDecay 1 2 * r⁻¹ * scaledBracketBump 2 r x := by
      unfold scaledBracketBump bracketBump
      ring
end Auto
