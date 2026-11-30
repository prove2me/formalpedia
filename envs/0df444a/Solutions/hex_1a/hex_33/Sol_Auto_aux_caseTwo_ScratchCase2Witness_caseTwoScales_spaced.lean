-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwoScales_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:08.653307+00:00
-- url     : https://prove2.me/submissions/46bb2eef-30fe-4c33-a649-1b2522e1b3d5

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_90.hex_8f.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoSlotNat_spaced
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Witness
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (b : ℕ)
    (m : Fin 2 → ℕ) (r : Fin 2) :
    SpacedSequence (caseTwoScales γ i lam b m r) := by
  unfold caseTwoScales
  exact smul_mem_A (caseTwoSlotNat_spaced γ i lam hlam b r) (pow_pos (by norm_num) _)
end Auto.aux_caseTwo.ScratchCase2Witness
