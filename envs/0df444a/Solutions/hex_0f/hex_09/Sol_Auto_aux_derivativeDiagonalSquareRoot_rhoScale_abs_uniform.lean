-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_rhoScale_abs_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:56.767921+00:00
-- url     : https://prove2.me/submissions/3cfceba8-d1c5-4f93-94a9-f077eee9e425

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_91.hex_78.Thm_Auto_aux_diagonalSquareRoot_rhoScale_nonneg_bound
public import Theorems.hex_92.hex_19.Thm_Auto_aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv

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
    |aux_diagonalSquareRoot_rhoScale r x| ≤ C_squareRootGaussianDecay * r⁻¹ := by
  have h := aux_diagonalSquareRoot_rhoScale_nonneg_bound r x hr
  rw [abs_of_nonneg h.1]
  have hC : 0 ≤ C_squareRootGaussianDecay := by
    rw [C_squareRootGaussianDecay]
    norm_num
  calc
    aux_diagonalSquareRoot_rhoScale r x ≤
        C_squareRootGaussianDecay * scaledBracketBump 2 r x := h.2
    _ ≤ C_squareRootGaussianDecay * r⁻¹ :=
      mul_le_mul_of_nonneg_left
        (aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv hr) hC
end Auto
