-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwoExactSlotOf_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:04.031521+00:00
-- url     : https://prove2.me/submissions/1c8a98d5-8833-4980-b77c-a10ae7c86f75

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le
public import Theorems.hex_43.hex_ff.Thm_Auto_aux_hKernelGaussianMultiset_valid
public import Theorems.hex_13.hex_a6.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwo_within_mono
public import Theorems.hex_86.hex_a4.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwo_within_max
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm
public import Theorems.hex_3f.hex_dd.Thm_Auto_sequenceDistance_triangle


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
    (i : Fin γ.k) (lam : ℤ → ℝ) (h : ℕ)
    (hlam : WithinSequenceDistance (γ.scales i 1) lam (geometricDelta γ + h))
    (q : SequencePair × Fin 2) (hq : q ∈ aux_hKernelGaussianMultiset γ i) (r : Fin 5) :
    sequencePairDistance (caseTwoExactSlotOf lam q r).1 ≤
      ((2 * (geometricDelta γ + h) : ℕ) : WithTop ℕ) := by
  let a : ℤ → ℝ := γ.scales i 1
  let d : ℕ := geometricDelta γ
  have ha : SpacedSequence a := γ.scales_spaced i 1
  have hvalid := aux_hKernelGaussianMultiset_valid γ i q hq
  have hq₀ : WithinSequenceDistance a (q.1 0) d := by
    apply aux_withinSequenceDistance_of_sequenceDistance_le ha
    simpa [a, d] using hvalid.1.2
  have hq₁ : WithinSequenceDistance a (q.1 1) d := by
    apply aux_withinSequenceDistance_of_sequenceDistance_le ha
    simpa [a, d] using hvalid.2.2
  have hq₀wide : WithinSequenceDistance a (q.1 0) (d + h) :=
    caseTwo_within_mono ha hq₀ (Nat.le_add_right _ _)
  have hq₁wide : WithinSequenceDistance a (q.1 1) (d + h) :=
    caseTwo_within_mono ha hq₁ (Nat.le_add_right _ _)
  have hlam' : WithinSequenceDistance a lam (d + h) := by
    simpa [a, d] using hlam
  have hmaxq : WithinSequenceDistance a (caseTwoMaxScale q) (d + h) := by
    unfold caseTwoMaxScale
    exact caseTwo_within_max hq₀wide hq₁wide
  have hmaxlam : WithinSequenceDistance a (caseTwoLambdaMaxScale lam q) (d + h) := by
    unfold caseTwoLambdaMaxScale
    exact caseTwo_within_max hlam' hq₁wide
  have hq₀a : SequenceDistance (q.1 0) a ≤ (d : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    exact aux_sequenceDistance_le_of_within hq₀
  have hq₁a : SequenceDistance (q.1 1) a ≤ (d : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    exact aux_sequenceDistance_le_of_within hq₁
  have haq₁ : SequenceDistance a (q.1 1) ≤ (d : WithTop ℕ) :=
    aux_sequenceDistance_le_of_within hq₁
  have hlam_a : SequenceDistance lam a ≤ ((d + h : ℕ) : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    exact aux_sequenceDistance_le_of_within hlam'
  have hmaxq_dist : SequenceDistance a (caseTwoMaxScale q) ≤ ((d + h : ℕ) : WithTop ℕ) :=
    aux_sequenceDistance_le_of_within hmaxq
  have hmaxlam_dist :
      SequenceDistance a (caseTwoLambdaMaxScale lam q) ≤ ((d + h : ℕ) : WithTop ℕ) :=
    aux_sequenceDistance_le_of_within hmaxlam
  have hfirst : SequenceDistance (q.1 0) (caseTwoLambdaMaxScale lam q) ≤
      ((2 * (d + h) : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance (q.1 0) (caseTwoLambdaMaxScale lam q) ≤
          SequenceDistance (q.1 0) a + SequenceDistance a (caseTwoLambdaMaxScale lam q) :=
        sequenceDistance_triangle _ _ _
      _ ≤ (d : WithTop ℕ) + ((d + h : ℕ) : WithTop ℕ) :=
        add_le_add hq₀a hmaxlam_dist
      _ ≤ ((2 * (d + h) : ℕ) : WithTop ℕ) := by
        norm_cast
        omega
  have hsecond : SequenceDistance lam (caseTwoMaxScale q) ≤
      ((2 * (d + h) : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance lam (caseTwoMaxScale q) ≤
          SequenceDistance lam a + SequenceDistance a (caseTwoMaxScale q) :=
        sequenceDistance_triangle _ _ _
      _ ≤ ((d + h : ℕ) : WithTop ℕ) + ((d + h : ℕ) : WithTop ℕ) :=
        add_le_add hlam_a hmaxq_dist
      _ = ((2 * (d + h) : ℕ) : WithTop ℕ) := by
        norm_cast
        omega
  have hpad : SequenceDistance (q.1 0) (q.1 1) ≤
      ((2 * (d + h) : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance (q.1 0) (q.1 1) ≤
          SequenceDistance (q.1 0) a + SequenceDistance a (q.1 1) :=
        sequenceDistance_triangle _ _ _
      _ ≤ (d : WithTop ℕ) + (d : WithTop ℕ) := by
        exact add_le_add hq₀a haq₁
      _ ≤ ((2 * (d + h) : ℕ) : WithTop ℕ) := by
        norm_cast
        omega
  change sequencePairDistance (caseTwoExactSlotOf lam q r).1 ≤
    ((2 * (d + h) : ℕ) : WithTop ℕ)
  unfold sequencePairDistance
  by_cases hqu : q.2 = 0
  · by_cases hr0 : r = 0
    · simp only [caseTwoExactSlotOf, dif_pos hqu, if_pos hr0, aux_sequencePairOf]
      change SequenceDistance (q.1 0) (caseTwoLambdaMaxScale lam q) ≤ _
      exact hfirst
    · by_cases hr1 : r = 1
      · simp only [caseTwoExactSlotOf, dif_pos hqu, if_neg hr0, if_pos hr1,
          aux_sequencePairOf]
        change SequenceDistance lam (caseTwoMaxScale q) ≤ _
        exact hsecond
      · by_cases hr2 : r = 2
        · simp only [caseTwoExactSlotOf, dif_pos hqu, if_neg hr0, if_neg hr1,
            if_pos hr2, aux_sequencePairOf]
          change SequenceDistance lam (caseTwoMaxScale q) ≤ _
          exact hsecond
        · simpa [caseTwoExactSlotOf, hqu, hr0, hr1, hr2] using hpad
  · simpa [caseTwoExactSlotOf, hqu] using hpad
end Auto.aux_caseTwo.ScratchCase2Witness
