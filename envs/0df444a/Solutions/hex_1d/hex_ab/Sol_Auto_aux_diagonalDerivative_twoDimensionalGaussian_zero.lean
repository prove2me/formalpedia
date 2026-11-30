-- Prove2me | solution 1 for Auto.aux_diagonalDerivative_twoDimensionalGaussian_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:50.515543+00:00
-- url     : https://prove2.me/submissions/04af6ff6-9529-4cfd-a746-dd16056c8475

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d1.hex_13.Thm_Auto_aux_diagonalDerivative_product
public import Theorems.hex_d7.hex_39.Thm_Auto_gaussianRescale_hasDerivAt


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (t : Fin 2 → ℝ) (v : RealPlane) :
    aux_diagonalDerivative (twoDimensionalGaussian t 0) v =
      deriv (gaussianRescale (t 0)) v.1 * gaussianRescale (t 1) v.2 +
        gaussianRescale (t 0) v.1 * deriv (gaussianRescale (t 1)) v.2 := by
  change aux_diagonalDerivative
      (fun w : RealPlane => gaussianRescale (t 0) w.1 * gaussianRescale (t 1) w.2) v = _
  exact aux_diagonalDerivative_product
    (f := gaussianRescale (t 0)) (g := gaussianRescale (t 1))
    (gaussianRescale_hasDerivAt (t 0) v.1).differentiableAt
    (gaussianRescale_hasDerivAt (t 1) v.2).differentiableAt
end Auto
