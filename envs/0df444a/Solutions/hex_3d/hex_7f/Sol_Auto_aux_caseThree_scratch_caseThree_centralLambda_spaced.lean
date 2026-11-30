-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_centralLambda_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:40.060019+00:00
-- url     : https://prove2.me/submissions/e3b06140-e97d-4d67-a2de-e105aeae111a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (l : ℤ) (e : Fin 2) :
    SpacedSequence (fun j => γ.scales i 1 (j + l + (e : ℤ) - 1)) := by
  convert shift_mem_A (γ.scales_spaced i 1) (l + (e : ℤ) - 1) using 1
  funext j
  ring_nf
end Auto.aux_caseThree
