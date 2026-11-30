-- Prove2me | solution 1 for Auto.caseOne_sum_range30_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:24.517915+00:00
-- url     : https://prove2.me/submissions/e35bcbe9-90a4-4dfa-9b64-cdb291e68f54

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_8f.hex_b5.Thm_Auto_caseOneSlotNat_encode

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) {R : Type*} [AddCommMonoid R]
    (F : SequencePair × Fin 2 → R) :
    ∑ b ∈ caseOneB, F (caseOneSlotNat γ ι i b) =
      ∑ k : Fin 6, ∑ r : Fin 5,
        F (caseOneExactSlotOf (caseOneLambda γ ι i)
          (caseOneOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r) := by
  classical
  calc
    ∑ b ∈ caseOneB, F (caseOneSlotNat γ ι i b) =
        ∑ b : Fin 30, F (caseOneSlotNat γ ι i b) := by
      simpa [caseOneB] using
        (Finset.sum_range (fun b : ℕ => F (caseOneSlotNat γ ι i b)))
    _ = ∑ kr : Fin 6 × Fin 5,
        F (caseOneExactSlotOf (caseOneLambda γ ι i)
          (caseOneOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm kr.1)) kr.2) := by
      let e : Fin 6 × Fin 5 ≃ Fin 30 := finProdFinEquiv
      symm
      refine Fintype.sum_equiv e
        (fun kr => F (caseOneExactSlotOf (caseOneLambda γ ι i)
          (caseOneOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm kr.1)) kr.2))
        (fun b => F (caseOneSlotNat γ ι i b)) ?_
      intro kr
      apply congrArg F
      have he : (e kr).1 = kr.1.1 * 5 + kr.2.1 := by
        change kr.2.1 + 5 * kr.1.1 = kr.1.1 * 5 + kr.2.1
        omega
      rw [he, caseOneSlotNat_encode]
    _ = ∑ k : Fin 6, ∑ r : Fin 5,
        F (caseOneExactSlotOf (caseOneLambda γ ι i)
          (caseOneOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r) := by
      simpa using (Fintype.sum_prod_type (fun kr : Fin 6 × Fin 5 =>
        F (caseOneExactSlotOf (caseOneLambda γ ι i)
          (caseOneOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm kr.1)) kr.2)))
end Auto
