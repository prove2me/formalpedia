-- Prove2me | solution 1 for Auto.aux_dominatingGaussianTerm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:43:17.858643+00:00
-- url     : https://prove2.me/submissions/792d69b2-cb85-434a-9ad0-91b8af807768

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_dd.Thm_Auto_aux_gaussianRescale_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (p : SequencePair)
    (hp : ∀ r : Fin 2, SpacedSequence (p r)) (u : Fin 2) (j : ℤ)
    (v : RealPlane) :
    0 ≤ aux_dominatingGaussianTerm p u j v := by
  unfold aux_dominatingGaussianTerm twoDimensionalGaussian
  exact mul_nonneg
    (aux_gaussianRescale_nonneg ((hp 0 j).1) _)
    (aux_gaussianRescale_nonneg ((hp 1 j).1) _)
end Auto
