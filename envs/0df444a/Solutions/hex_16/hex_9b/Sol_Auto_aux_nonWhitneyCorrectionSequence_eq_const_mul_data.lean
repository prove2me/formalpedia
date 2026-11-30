-- Prove2me | solution 1 for Auto.aux_nonWhitneyCorrectionSequence_eq_const_mul_data
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:11:43.281274+00:00
-- url     : https://prove2.me/submissions/81a0ea05-9dcd-485d-9d19-1fd6c03ecdd8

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
theorem _root_.solution
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1)
    (hcancel : ∀ (j : ℤ) (xi : ℝ),
      aux_fourierPlane (aux_nonWhitneyCorrection phi0 phi1 a j) (xi, -xi) = 0) :
    (fun j => aux_liftPlaneKernel (aux_nonWhitneyCorrection phi0 phi1 a j)) =
      (fun j y => aux_nonWhitneyCorrectionConstant *
        aux_liftPlaneKernel ((aux_nonWhitneyData a ha phi0 phi1 hpair hcancel).kernel j) y) := by
  funext j y
  change aux_nonWhitneyCorrection phi0 phi1 a j (y.1 0, y.2 0) =
    aux_nonWhitneyCorrectionConstant *
      (aux_nonWhitneyCorrectionConstant⁻¹ *
        aux_nonWhitneyCorrection phi0 phi1 a j (y.1 0, y.2 0))
  field_simp [ne_of_gt aux_nonWhitneyCorrectionConstant_pos]
end Auto
