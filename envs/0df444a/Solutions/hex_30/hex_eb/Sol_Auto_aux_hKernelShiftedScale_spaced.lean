-- Prove2me | solution 1 for Auto.aux_hKernelShiftedScale_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:20:23.637373+00:00
-- url     : https://prove2.me/submissions/b0aabe5c-53aa-4fad-a5dc-edee59470eb6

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
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (m r : Fin 2) : SpacedSequence (aux_hKernelShiftedScale γ i m r) := by
  convert shift_mem_A (γ.scales_spaced i r) ((m : ℤ) - 1) using 1
  ext j
  simp [aux_hKernelShiftedScale]
  ring_nf
end Auto
