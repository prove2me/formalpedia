-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_preGaussian_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:11:14.419343+00:00
-- url     : https://prove2.me/submissions/9b7c0e6d-7b2d-41f7-afbd-21d628508f3c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_ef.hex_21.Thm_Auto_aux_caseTwo_scratch_caseTwo_outer_scaled_from_occurrences
public import Theorems.hex_95.hex_c3.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_HPackage_explicit
public import Theorems.hex_cf.hex_a1.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_primitive_occurrence_integrable_at
public import Theorems.hex_33.hex_e3.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_representation
public import Theorems.hex_6f.hex_c2.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_occurrence_to_slots_at
public import Theorems.hex_75.hex_da.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_multiset_slot_sum_reindex
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) (hnegative : ι.1.1 < 0) :
    |nMultiplier γ hkn ι i j v| ≤
      C_hKernelDerivativeEstimateGaussianDomination *
        ((27 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
          C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) *
        ∑ b ∈ ScratchCase2Witness.caseTwoB,
          aux_kernelBracketProduct
            (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b) j v := by
  classical
  let P : Multiset (SequencePair × Fin 2) := aux_hKernelGaussianMultiset γ i
  let D : ℝ :=
    (27 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
      C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
      Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)
  let S : (SequencePair × Fin 2) → ℝ := fun q =>
    ∑ r : Fin 5, scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i) q j v r
  have hP : aux_HKernelDerivativeGaussianBound γ i P := by
    dsimp [P]
    exact scratch_caseTwo_HPackage_explicit γ i
  have hrep : nMultiplier γ hkn ι i j v = ∫ p : ℝ,
      scratch_caseTwoPrimitive γ hkn ι i j p *
        aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p) := by
    exact scratch_caseTwo_representation γ hkn ι i j v hnegative P hP
  have hint : ∀ q ∈ P, Integrable (fun p : ℝ =>
      |scratch_caseTwoPrimitive γ hkn ι i j p| *
        (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) := by
    intro q hq
    exact scratch_caseTwo_primitive_occurrence_integrable_at γ hkn ι i j hnegative P hP q hq v
  have hstd : 0 ≤ C_standardBumpPropertiesTilde 0 3 := by
    rw [show C_standardBumpPropertiesTilde 0 3 = (2 : ℝ) ^ (33 : ℕ) by
      norm_num [C_standardBumpPropertiesTilde]]
    positivity
  have hfour : 0 ≤ C_fourScaleGaussianKernel 3 := by
    have hgauss : 0 ≤ max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate 3) :=
      (aux_C_gaussianBumpEstimate_nonneg 0).trans (le_max_left _ _)
    have hsecond : 0 ≤ max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate 3) :=
      (aux_C_secondGaussianEstimate_nonneg 0).trans (le_max_left _ _)
    unfold C_fourScaleGaussianKernel C_smoothDecay2
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hgauss)
      (mul_nonneg (by positivity) hsecond)
  have htri : 0 ≤ C_bumpTriangle 1 1 2 2 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde, Real.rpow_natCast]
  have htwo : 0 ≤ C_twoBumpEstimate 2 2 := by
    norm_num [C_twoBumpEstimate]
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hocc : ∀ q ∈ P,
      (∫ p : ℝ, |scratch_caseTwoPrimitive γ hkn ι i j p| *
        (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤ D * S q := by
    intro q hq
    simpa [D, S] using scratch_caseTwo_occurrence_to_slots_at γ hkn ι i j
      hnegative P hP q hq v
  have houter := scratch_caseTwo_outer_scaled_from_occurrences γ hkn ι i j v P hP
    (scratch_caseTwoPrimitive γ hkn ι i j) D S hrep hint hD hocc
  have hreindex : (P.map S).sum = ∑ b ∈ ScratchCase2Witness.caseTwoB,
      aux_kernelBracketProduct
        (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b) j v := by
    dsimp [P, S]
    exact scratch_caseTwo_multiset_slot_sum_reindex γ ι i j v
  calc
    |nMultiplier γ hkn ι i j v| ≤
        C_hKernelDerivativeEstimateGaussianDomination * D * (P.map S).sum := houter
    _ = C_hKernelDerivativeEstimateGaussianDomination * D *
        ∑ b ∈ ScratchCase2Witness.caseTwoB,
          aux_kernelBracketProduct
            (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b) j v := by
      rw [hreindex]
    _ = _ := by rfl
end Auto.aux_caseTwo.ScratchCase2Cohesive
