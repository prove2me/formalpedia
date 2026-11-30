-- Prove2me | solution 1 for Auto.caseOneExactSlotOf_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:55.975684+00:00
-- url     : https://prove2.me/submissions/a2907e31-87f0-44f9-a8ef-139309a4df83

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le
public import Theorems.hex_43.hex_ff.Thm_Auto_aux_hKernelGaussianMultiset_valid
public import Theorems.hex_62.hex_f2.Thm_Auto_caseOneLambda_spaced
public import Theorems.hex_1f.hex_41.Thm_Auto_caseOneLambda_within
public import Theorems.hex_e6.hex_9d.Thm_Auto_caseOne_distance_sqrt_q_lam
public import Theorems.hex_10.hex_ee.Thm_Auto_caseOne_distance_sqrt_lam_inv_sqrt_max
public import Theorems.hex_95.hex_04.Thm_Auto_caseOne_distance_sqrt_lam_q
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hpositive : 0 < ι.1.1)
    (q : SequencePair × Fin 2) (hq : q ∈ aux_hKernelGaussianMultiset γ i) (r : Fin 5) :
    sequencePairDistance (caseOneExactSlotOf (caseOneLambda γ ι i) q r).1 ≤
      ((2 * (geometricDelta γ + ι.1.1.natAbs) : ℕ) : WithTop ℕ) := by
  let a : ℤ → ℝ := γ.scales i 1
  let d : ℕ := geometricDelta γ
  let h : ℕ := ι.1.1.natAbs
  let lam : ℤ → ℝ := caseOneLambda γ ι i
  have ha : SpacedSequence a := γ.scales_spaced i 1
  have hlam : WithinSequenceDistance a lam (d + h) := by
    simpa [a, d, h, lam] using caseOneLambda_within γ ι i
  have hlam_mem : SpacedSequence lam := by
    simpa [lam] using caseOneLambda_spaced γ ι i
  have hh : 1 ≤ h := by
    dsimp [h]
    have hnatpos : 0 < ι.1.1.natAbs := Int.natAbs_pos.mpr (ne_of_gt hpositive)
    omega
  have hvalid := aux_hKernelGaussianMultiset_valid γ i q hq
  have hq₀ : WithinSequenceDistance a (q.1 0) d := by
    apply aux_withinSequenceDistance_of_sequenceDistance_le ha
    simpa [a, d] using hvalid.1.2
  have hq₁ : WithinSequenceDistance a (q.1 1) d := by
    apply aux_withinSequenceDistance_of_sequenceDistance_le ha
    simpa [a, d] using hvalid.2.2
  have hM1zero := caseOne_distance_sqrt_lam_inv_sqrt_max hq₀ hq₁ hlam hlam_mem hh
  have hM1one := caseOne_distance_sqrt_lam_q hq₁ hlam hlam_mem hh
  have hM2zero := caseOne_distance_sqrt_q_lam hq₀ hlam hlam_mem hh
  have hM2one := caseOne_distance_sqrt_q_lam hq₁ hlam hlam_mem hh
  change sequencePairDistance (caseOneExactSlotOf lam q r).1 ≤ ((2 * (d + h) : ℕ) : WithTop ℕ)
  unfold sequencePairDistance
  by_cases hr0 : r = 0
  · by_cases hu : q.2 = 0
    · simpa [caseOneExactSlotOf, hr0, hu, caseOneExactM1Scale, aux_sequencePairOf] using hM1zero
    · simpa [caseOneExactSlotOf, hr0, hu, caseOneExactM1Scale, aux_sequencePairOf] using hM1one
  by_cases hu : q.2 = 0
  · by_cases hr1 : r = 1
    · simpa [caseOneExactSlotOf, hr0, hu, hr1, aux_sequencePairOf] using hM2zero
    by_cases hr2 : r = 2
    · rw [sequenceDistance_comm]
      simpa [caseOneExactSlotOf, hr0, hu, hr1, hr2, aux_sequencePairOf] using hM2one
    by_cases hr3 : r = 3
    · rw [sequenceDistance_comm]
      simpa [caseOneExactSlotOf, hr0, hu, hr1, hr2, hr3, aux_sequencePairOf] using hM2zero
    · rw [sequenceDistance_comm]
      simpa [caseOneExactSlotOf, hr0, hu, hr1, hr2, hr3, aux_sequencePairOf] using hM2one
  · simpa [caseOneExactSlotOf, hr0, hu, caseOneExactM1Scale, aux_sequencePairOf] using hM1one
end Auto
