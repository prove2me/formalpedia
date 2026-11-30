-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThreeSlotTerm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:40:22.143253+00:00
-- url     : https://prove2.me/submissions/da53b1ad-26b2-40d3-9296-8835b49647a9

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_7a.hex_84.Thm_Auto_aux_kernelBracketProduct_nonneg
public import Theorems.hex_f2.hex_a4.Thm_Auto_aux_caseThree_scratch_caseThreeExactSlotOf_spaced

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
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (v : RealPlane) (r : Fin 3) :
    0 ≤ scratch_caseThreeSlotTerm lam q j v r := by
  have hs := scratch_caseThreeExactSlotOf_spaced lam hlam q hq r
  unfold scratch_caseThreeSlotTerm
  exact aux_kernelBracketProduct_nonneg _ hs j v
end Auto.aux_caseThree
