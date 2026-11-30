-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_twoLambda_occurrence_to_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:25.33905+00:00
-- url     : https://prove2.me/submissions/a569bfa7-7f8c-42f2-a41d-cc3ee557d8e4

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_a9.hex_6d.Thm_Auto_aux_caseThree_scratch_caseThree_weighted_kernel_integrable
public import Theorems.hex_eb.hex_bb.Thm_Auto_aux_caseThree_scratch_caseThree_occurrence_to_slots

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
    (lamMinus lamPlus : ℤ → ℝ) (hminus : SpacedSequence lamMinus)
    (hplus : SpacedSequence lamPlus) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (v : RealPlane) :
    (∫ p : ℝ,
      (scaledBracketBump 2 (lamMinus j) p + scaledBracketBump 2 (lamPlus j) p) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
      (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
        ∑ e : Fin 2, ∑ r : Fin 3,
          scratch_caseThreeSlotTerm (scratch_caseThreeLambda lamMinus lamPlus e) q j v r := by
  let D : ℝ := 9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2
  let Sminus : ℝ := ∑ r : Fin 3, scratch_caseThreeSlotTerm lamMinus q j v r
  let Splus : ℝ := ∑ r : Fin 3, scratch_caseThreeSlotTerm lamPlus q j v r
  have hintMinus := scratch_caseThree_weighted_kernel_integrable q j v (lamMinus j)
    (hq 0) (hq 1) ((hminus j).1)
  have hintPlus := scratch_caseThree_weighted_kernel_integrable q j v (lamPlus j)
    (hq 0) (hq 1) ((hplus j).1)
  have hminusBound := scratch_caseThree_occurrence_to_slots lamMinus hminus q hq j v
  have hplusBound := scratch_caseThree_occurrence_to_slots lamPlus hplus q hq j v
  have hsum : (∑ e : Fin 2, ∑ r : Fin 3,
      scratch_caseThreeSlotTerm (scratch_caseThreeLambda lamMinus lamPlus e) q j v r) =
      Sminus + Splus := by
    simp [Sminus, Splus, scratch_caseThreeLambda, Fin.sum_univ_succ]
  have hintegral :
      (∫ p : ℝ,
        (scaledBracketBump 2 (lamMinus j) p + scaledBracketBump 2 (lamPlus j) p) *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) =
        ∫ p : ℝ, scaledBracketBump 2 (lamMinus j) p *
            aux_kernelBracketProduct q j (v.1 - p, v.2 - p) +
          scaledBracketBump 2 (lamPlus j) p *
            aux_kernelBracketProduct q j (v.1 - p, v.2 - p) := by
    apply integral_congr_ae
    filter_upwards [] with p
    ring
  rw [hintegral, integral_add hintMinus hintPlus]
  calc
    (∫ p : ℝ, scaledBracketBump 2 (lamMinus j) p *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) +
        ∫ p : ℝ, scaledBracketBump 2 (lamPlus j) p *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p) ≤ D * Sminus + D * Splus :=
      add_le_add (by simpa [D, Sminus] using hminusBound)
        (by simpa [D, Splus] using hplusBound)
    _ = D * (Sminus + Splus) := by ring
    _ = _ := by rw [hsum]
end Auto.aux_caseThree
