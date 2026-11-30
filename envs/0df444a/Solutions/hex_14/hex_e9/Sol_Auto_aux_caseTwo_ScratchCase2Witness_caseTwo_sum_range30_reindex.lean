-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwo_sum_range30_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:42.943129+00:00
-- url     : https://prove2.me/submissions/e3473e36-64e5-488c-acc6-f3b6b04e6c76

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_45.hex_d0.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoSlotNat_encode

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
    (i : Fin γ.k) (lam : ℤ → ℝ) {R : Type*} [AddCommMonoid R]
    (F : SequencePair × Fin 2 → R) :
    ∑ b ∈ caseTwoB, F (caseTwoSlotNat γ i lam b) =
      ∑ k : Fin 6, ∑ r : Fin 5,
        F (caseTwoExactSlotOf lam
          (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r) := by
  classical
  calc
    ∑ b ∈ caseTwoB, F (caseTwoSlotNat γ i lam b) =
        ∑ b : Fin 30, F (caseTwoSlotNat γ i lam b) := by
      simpa [caseTwoB] using
        (Finset.sum_range (fun b : ℕ => F (caseTwoSlotNat γ i lam b)))
    _ = ∑ kr : Fin 6 × Fin 5,
        F (caseTwoExactSlotOf lam
          (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm kr.1)) kr.2) := by
      let e : Fin 6 × Fin 5 ≃ Fin 30 := finProdFinEquiv
      symm
      refine Fintype.sum_equiv e
        (fun kr => F (caseTwoExactSlotOf lam
          (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm kr.1)) kr.2))
        (fun b => F (caseTwoSlotNat γ i lam b)) ?_
      intro kr
      apply congrArg F
      have he : (e kr).1 = kr.1.1 * 5 + kr.2.1 := by
        change kr.2.1 + 5 * kr.1.1 = kr.1.1 * 5 + kr.2.1
        omega
      rw [he, caseTwoSlotNat_encode]
    _ = ∑ k : Fin 6, ∑ r : Fin 5,
        F (caseTwoExactSlotOf lam
          (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r) := by
      simpa using (Fintype.sum_prod_type (fun kr : Fin 6 × Fin 5 =>
        F (caseTwoExactSlotOf lam
          (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm kr.1)) kr.2)))
end Auto.aux_caseTwo.ScratchCase2Witness
