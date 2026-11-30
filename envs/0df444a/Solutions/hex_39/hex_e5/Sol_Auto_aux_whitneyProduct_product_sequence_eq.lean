-- Prove2me | solution 1 for Auto.aux_whitneyProduct_product_sequence_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:37.193233+00:00
-- url     : https://prove2.me/submissions/d0535af7-e3da-4c51-a3db-f8ded6652242

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) xi‖ ≤ 1)
    (hpsi : psi ≠ 0) (a : ℤ → ℝ) :
    aux_whitneyProductSequence psi a =
      fun j y => (2 : ℝ) ^ 12 *
        aux_whitneySequence
          (aux_whitneyProduct_productData psi hsupport hderiv hpsi).kernel a j y := by
  funext j y
  simp only [aux_whitneyProductSequence, aux_whitneySequence, aux_liftPlaneKernel,
    aux_planeRescale, aux_whitneyProduct_productData]
  change (a j)⁻¹ * psi ((a j)⁻¹ * y.1 0) *
      ((a j)⁻¹ * psi ((a j)⁻¹ * y.2 0)) =
    (2 : ℝ) ^ 12 * ((a j)⁻¹ ^ 2 *
      (aux_whitneyProduct_productC * (psi ((a j)⁻¹ * y.1 0) * psi ((a j)⁻¹ * y.2 0))) )
  norm_num [aux_whitneyProduct_productC]
  ring
end Auto
