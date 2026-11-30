-- Prove2me | solution 1 for Auto.orthogonalDomination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:23.225401+00:00
-- url     : https://prove2.me/submissions/3c0abed2-824f-4611-b475-35e3630ae961

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_bb.hex_d7.Thm_Auto_aux_orthogonalDomination_transverse_pos
public import Theorems.hex_c5.hex_03.Thm_Auto_aux_orthogonalDomination_coordinate_first
public import Theorems.hex_f7.hex_fd.Thm_Auto_aux_orthogonalDomination_coordinate_second
public import Theorems.hex_41.hex_ef.Thm_Auto_aux_orthogonalDomination_square_add_square
public import Theorems.hex_c7.hex_dd.Thm_Auto_aux_orthogonalDomination_algebra

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (α₀ α₁ x : EuclideanSpace ℝ (Fin 2))
    (hα₀ : ‖α₀‖ = 1) (hα₁ : ‖α₁‖ = 1)
    (hlin : LinearIndependent ℝ ![α₀, α₁]) :
    |inner ℝ x ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₀)| ≤
        2 * |inner ℝ α₀
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)|⁻¹ *
          |inner ℝ x α₁| ∨
      |inner ℝ x ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)| ≤
        2 * |inner ℝ α₀
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)|⁻¹ *
          |inner ℝ x α₀| := by
  exact aux_orthogonalDomination_algebra
    |inner ℝ α₀ ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)|
    |inner ℝ α₀ α₁|
    |inner ℝ x α₀|
    |inner ℝ x α₁|
    |inner ℝ x ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₀)|
    |inner ℝ x ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)|
    (aux_orthogonalDomination_transverse_pos
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation α₀ α₁ hα₀ hα₁ hlin)
    (abs_nonneg _)
    (abs_nonneg _)
    (aux_orthogonalDomination_square_add_square
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation α₀ α₁ hα₀ hα₁)
    (aux_orthogonalDomination_coordinate_first
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation α₀ α₁ x hα₀)
    (aux_orthogonalDomination_coordinate_second
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation α₀ α₁ x hα₀)
end Auto
