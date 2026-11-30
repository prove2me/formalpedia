-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwo_within_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:12.98987+00:00
-- url     : https://prove2.me/submissions/733e0985-f89f-4895-8e8a-8de86a7d8502

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_93.hex_be.Thm_Auto_aux_spacedSequence_monotone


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
theorem _root_.solution {a q : ℤ → ℝ} {d e : ℕ} (ha : SpacedSequence a)
    (hq : WithinSequenceDistance a q d) (hde : d ≤ e) :
    WithinSequenceDistance a q e := by
  intro j
  constructor
  · calc
      a (j - e) ≤ a (j - d) := aux_spacedSequence_monotone ha (by omega)
      _ ≤ q j := (hq j).1
  · calc
      q j ≤ a (j + d) := (hq j).2
      _ ≤ a (j + e) := aux_spacedSequence_monotone ha (by omega)
end Auto.aux_caseTwo.ScratchCase2Witness
