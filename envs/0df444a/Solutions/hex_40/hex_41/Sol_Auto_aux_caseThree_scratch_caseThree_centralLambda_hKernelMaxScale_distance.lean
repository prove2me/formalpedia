-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_centralLambda_hKernelMaxScale_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:29.181137+00:00
-- url     : https://prove2.me/submissions/76e54094-5936-4156-9fa2-764d07af7223

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le
public import Theorems.hex_cb.hex_8f.Thm_Auto_aux_caseThree_scratch_caseThree_centralLambda_hKernelShiftedScale_distance
public import Theorems.hex_3d.hex_7f.Thm_Auto_aux_caseThree_scratch_caseThree_centralLambda_spaced
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within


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
    (γ : GeometricParameters n) (i : Fin γ.k) (l : ℤ)
    (hl : l.natAbs ≤ geometricDelta γ) (e m : Fin 2) :
    SequenceDistance (fun j => γ.scales i 1 (j + l + (e : ℤ) - 1))
      (aux_hKernelMaxScale γ i m) ≤
        ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by
  let lam : ℤ → ℝ := fun j => γ.scales i 1 (j + l + (e : ℤ) - 1)
  let d : ℕ := geometricDelta γ
  have hlam : SpacedSequence lam := by
    simpa [lam] using scratch_caseThree_centralLambda_spaced γ i l e
  have hzero : WithinSequenceDistance lam (aux_hKernelShiftedScale γ i m 0) (2 * d) := by
    apply aux_withinSequenceDistance_of_sequenceDistance_le hlam
    simpa [lam, d] using
      scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e m 0
  have hone : WithinSequenceDistance lam (aux_hKernelShiftedScale γ i m 1) (2 * d) := by
    apply aux_withinSequenceDistance_of_sequenceDistance_le hlam
    simpa [lam, d] using
      scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e m 1
  apply aux_sequenceDistance_le_of_within
  intro j
  constructor
  · change lam (j - ((2 * d : ℕ) : ℤ)) ≤
      max (aux_hKernelShiftedScale γ i m 0 j) (aux_hKernelShiftedScale γ i m 1 j)
    exact (hzero j).1.trans (le_max_left _ _)
  · change max (aux_hKernelShiftedScale γ i m 0 j) (aux_hKernelShiftedScale γ i m 1 j) ≤
      lam (j + ((2 * d : ℕ) : ℤ))
    exact max_le (hzero j).2 (hone j).2
end Auto.aux_caseThree
