-- Prove2me | solution 1 for Auto.caseOneSlotNat_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:16.933529+00:00
-- url     : https://prove2.me/submissions/c83394ff-a8ec-4a57-ae65-15eaca20aac8

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_84.hex_03.Thm_Auto_caseOneOccurrence_mem
public import Theorems.hex_1b.hex_80.Thm_Auto_caseOneExactSlotOf_distance_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hpositive : 0 < ι.1.1) (b : ℕ) :
    sequencePairDistance (caseOneSlotNat γ ι i b).1 ≤
      ((2 * (geometricDelta γ + ι.1.1.natAbs) : ℕ) : WithTop ℕ) := by
  let P : Multiset (SequencePair × Fin 2) := aux_hKernelGaussianMultiset γ i
  let k : Fin P.card := Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm
    (caseOneSlotIndex b).1
  let q : SequencePair × Fin 2 := caseOneOccurrence P k
  have hqmem : q ∈ P := caseOneOccurrence_mem P k
  have hslot := caseOneExactSlotOf_distance_bound γ ι i hpositive q (by
    simpa [P] using hqmem) (caseOneSlotIndex b).2
  simpa [caseOneSlotNat, P, k, q] using hslot
end Auto
