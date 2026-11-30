-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThreeLambdaMinus_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:51:10.788642+00:00
-- url     : https://prove2.me/submissions/24619ea2-4fd1-42d3-9f19-6a7cde6eb749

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
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) :
    SpacedSequence (scratch_caseThreeLambdaMinus γ ι i) := by
  convert shift_mem_A (γ.scales_spaced i 1) (ι.1.2 - 1) using 1
  funext j
  simp [scratch_caseThreeLambdaMinus]
  ring_nf
end Auto.aux_caseThree
