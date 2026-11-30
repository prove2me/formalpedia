-- Prove2me | solution 1 for Auto.aux_orthogonalDomination_square_add_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:20:56.527763+00:00
-- url     : https://prove2.me/submissions/459368b7-8368-4c63-abe3-db1f72d38aaa

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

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
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (α₀ α₁ : E)
    (hα₀ : ‖α₀‖ = 1) (hα₁ : ‖α₁‖ = 1) :
    |inner ℝ α₀ (o.rightAngleRotation α₁)| ^ 2 + |inner ℝ α₀ α₁| ^ 2 = 1 := by
  have h := o.inner_sq_add_areaForm_sq α₀ α₁
  rw [hα₀, hα₁] at h
  rw [o.inner_rightAngleRotation_right α₀ α₁, sq_abs, sq_abs]
  nlinarith [h]
end Auto
