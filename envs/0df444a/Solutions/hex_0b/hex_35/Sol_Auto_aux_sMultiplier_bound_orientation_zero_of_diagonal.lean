-- Prove2me | solution 1 for Auto.aux_sMultiplier_bound_orientation_zero_of_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:26:48.054385+00:00
-- url     : https://prove2.me/submissions/f54ff5cb-41c1-45f8-be58-da7549243cc8

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_ca.hex_aa.Thm_Auto_aux_scaledBracketBump_two_scale_le
public import Theorems.hex_02.hex_ff.Thm_Auto_aux_sqrt_sq_add_sq_between_max_and_two_mul_max
public import Theorems.hex_53.hex_6f.Thm_Auto_aux_C_diagonalSquareRoot_two_nonneg
public import Theorems.hex_74.hex_14.Thm_Auto_aux_hKernelMaxScale_spaced

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ)
    (horientation : γ.orientation i = 0)
    (hdiagonal : ∀ x : ℝ,
      |sMultiplier γ i j x| ≤ C_diagonalSquareRoot 2 *
        (scaledBracketBump 2 (aux_sMultiplierScale γ i (j - 1)) x +
          scaledBracketBump 2 (aux_sMultiplierScale γ i j) x)) :
    ∀ x : ℝ, |sMultiplier γ i j x| ≤ 2 * C_diagonalSquareRoot 2 *
      (scaledBracketBump 2 (aux_hKernelMaxScale γ i 0 j) x +
        scaledBracketBump 2 (aux_hKernelMaxScale γ i 1 j) x) := by
  intro x
  have hprev :
      aux_hKernelMaxScale γ i 0 j ≤ aux_sMultiplierScale γ i (j - 1) ∧
        aux_sMultiplierScale γ i (j - 1) ≤ 2 * aux_hKernelMaxScale γ i 0 j := by
    simpa [aux_hKernelMaxScale, aux_hKernelShiftedScale, aux_sMultiplierScale,
      horientation] using
      (aux_sqrt_sq_add_sq_between_max_and_two_mul_max
        ((γ.scales_spaced i 0 (j - 1)).1).le
        ((γ.scales_spaced i 1 (j - 1)).1).le)
  have hcurr :
      aux_hKernelMaxScale γ i 1 j ≤ aux_sMultiplierScale γ i j ∧
        aux_sMultiplierScale γ i j ≤ 2 * aux_hKernelMaxScale γ i 1 j := by
    simpa [aux_hKernelMaxScale, aux_hKernelShiftedScale, aux_sMultiplierScale,
      horientation] using
      (aux_sqrt_sq_add_sq_between_max_and_two_mul_max
        ((γ.scales_spaced i 0 j).1).le
        ((γ.scales_spaced i 1 j).1).le)
  have hprevBump := aux_scaledBracketBump_two_scale_le (x := x)
    ((aux_hKernelMaxScale_spaced γ i 0 j).1) hprev.1 hprev.2
  have hcurrBump := aux_scaledBracketBump_two_scale_le (x := x)
    ((aux_hKernelMaxScale_spaced γ i 1 j).1) hcurr.1 hcurr.2
  calc
    |sMultiplier γ i j x| ≤ C_diagonalSquareRoot 2 *
        (scaledBracketBump 2 (aux_sMultiplierScale γ i (j - 1)) x +
          scaledBracketBump 2 (aux_sMultiplierScale γ i j) x) := hdiagonal x
    _ ≤ C_diagonalSquareRoot 2 *
        (2 * scaledBracketBump 2 (aux_hKernelMaxScale γ i 0 j) x +
          2 * scaledBracketBump 2 (aux_hKernelMaxScale γ i 1 j) x) :=
      mul_le_mul_of_nonneg_left (add_le_add hprevBump hcurrBump)
        aux_C_diagonalSquareRoot_two_nonneg
    _ = 2 * C_diagonalSquareRoot 2 *
        (scaledBracketBump 2 (aux_hKernelMaxScale γ i 0 j) x +
          scaledBracketBump 2 (aux_hKernelMaxScale γ i 1 j) x) := by ring
end Auto
