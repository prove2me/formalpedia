-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_multiset_slot_sum_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:47.320246+00:00
-- url     : https://prove2.me/submissions/81ab5e17-3da7-4736-b74b-427c69d72bc5

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_8c.hex_d4.Thm_Auto_aux_caseThree_scratch_caseThree_sum_range36_reindex
public import Theorems.hex_3b.hex_be.Thm_Auto_aux_caseThree_scratch_caseThree_multiset_sum_eq_occurrence_sum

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
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ)
    (j : ℤ) (v : RealPlane) :
    ((aux_hKernelGaussianMultiset γ i).map
      (fun q => ∑ e : Fin 2, ∑ r : Fin 3,
        scratch_caseThreeSlotTerm (scratch_caseThreeLambda lamMinus lamPlus e) q j v r)).sum =
      ∑ b ∈ scratch_caseThreeB,
        aux_kernelBracketProduct
          (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) j v := by
  classical
  rw [scratch_caseThree_multiset_sum_eq_occurrence_sum]
  have hsum :
      (∑ k : Fin 6, ∑ e : Fin 2, ∑ r : Fin 3,
        scratch_caseThreeSlotTerm (scratch_caseThreeLambda lamMinus lamPlus e)
          (aux_caseTwo.ScratchCase2Witness.caseTwoOccurrence
            (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) j v r) =
      ∑ k : Fin (aux_hKernelGaussianMultiset γ i).card, ∑ e : Fin 2, ∑ r : Fin 3,
        scratch_caseThreeSlotTerm (scratch_caseThreeLambda lamMinus lamPlus e)
          (aux_caseTwo.ScratchCase2Witness.caseTwoOccurrence
            (aux_hKernelGaussianMultiset γ i) k) j v r := by
    let e : Fin 6 ≃ Fin (aux_hKernelGaussianMultiset γ i).card :=
      finCongr (aux_hKernelGaussianMultiset_card γ i).symm
    refine Fintype.sum_equiv e
      (fun k => ∑ e : Fin 2, ∑ r : Fin 3,
        scratch_caseThreeSlotTerm (scratch_caseThreeLambda lamMinus lamPlus e)
          (aux_caseTwo.ScratchCase2Witness.caseTwoOccurrence
            (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) j v r)
      (fun k => ∑ e : Fin 2, ∑ r : Fin 3,
        scratch_caseThreeSlotTerm (scratch_caseThreeLambda lamMinus lamPlus e)
          (aux_caseTwo.ScratchCase2Witness.caseTwoOccurrence
            (aux_hKernelGaussianMultiset γ i) k) j v r) ?_
    intro k
    simp [e]
  rw [← hsum]
  rw [scratch_caseThree_sum_range36_reindex γ i lamMinus lamPlus
    (fun s => aux_kernelBracketProduct s j v)]
  rfl
end Auto.aux_caseThree
