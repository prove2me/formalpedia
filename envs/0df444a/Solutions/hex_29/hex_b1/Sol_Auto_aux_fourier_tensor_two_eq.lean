-- Prove2me | solution 1 for Auto.aux_fourier_tensor_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:45:55.375853+00:00
-- url     : https://prove2.me/submissions/57b7f210-438a-48d6-9a85-a15592ffe53f

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_ff.hex_6d.Thm_Auto_aux_fourier_tensor_two

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (f g : ℝ → ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    FourierTransform.fourier (fun u : EuclideanSpace ℝ (Fin 2) =>
      (f (u 0) * g (u 1) : ℂ)) xi =
    FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 0) *
      FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (xi 1) := by
  exact aux_fourier_tensor_two f g xi
end Auto
