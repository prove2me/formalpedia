-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_u1_output_le_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:23.760133+00:00
-- url     : https://prove2.me/submissions/4578830c-6cca-4aab-9e4a-7ae86f70dab3

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_89.hex_fd.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoSlotTerm_nonneg
public import Theorems.hex_15.hex_75.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_sum_fin5

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s))
    (j : ℤ) (v : RealPlane) (hqu : q.2 = 1) :
    aux_kernelBracketProduct q j v ≤
      ∑ r : Fin 5, scratch_caseTwoSlotTerm lam q j v r := by
  have h0 := scratch_caseTwoSlotTerm_nonneg lam hlam q hq j v 0
  have h1 := scratch_caseTwoSlotTerm_nonneg lam hlam q hq j v 1
  have h2 := scratch_caseTwoSlotTerm_nonneg lam hlam q hq j v 2
  have h3 := scratch_caseTwoSlotTerm_nonneg lam hlam q hq j v 3
  have h4 := scratch_caseTwoSlotTerm_nonneg lam hlam q hq j v 4
  have hslot0 : scratch_caseTwoSlotTerm lam q j v 0 = aux_kernelBracketProduct q j v := by
    simp [scratch_caseTwoSlotTerm, ScratchCase2Witness.caseTwoExactSlotOf, hqu]
  rw [scratch_caseTwo_sum_fin5, ← hslot0]
  nlinarith
end Auto.aux_caseTwo.ScratchCase2Cohesive
