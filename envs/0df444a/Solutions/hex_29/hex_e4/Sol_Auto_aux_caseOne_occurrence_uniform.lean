-- Prove2me | solution 1 for Auto.aux_caseOne_occurrence_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:19.069047+00:00
-- url     : https://prove2.me/submissions/152f3546-9912-4062-91c4-2e18976273f1

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_a4.hex_c7.Thm_Auto_aux_caseOneExactSlotTerm_nonneg
public import Theorems.hex_d3.hex_0b.Thm_Auto_aux_caseOne_u0_rho_occurrence_of_package
public import Theorems.hex_62.hex_f2.Thm_Auto_caseOneLambda_spaced
public import Theorems.hex_a4.hex_65.Thm_Auto_aux_caseOne_m1_orientation_one_rho_occurrence_of_package
public import Theorems.hex_47.hex_01.Thm_Auto_aux_caseOne_m1_slot_zero
public import Theorems.hex_a8.hex_44.Thm_Auto_aux_caseOne_meanFour_nonneg
public import Theorems.hex_ba.hex_f9.Thm_Auto_aux_caseOne_twoBump_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hpositive : 0 < ι.1.1)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (w₀ w₁ : ℝ) :
    (∫ p : ℝ,
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) ≤
      (32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
        C_meanFourScaleGaussianKernel 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2)) *
          ∑ r : Fin 5,
            aux_caseOneExactSlotTerm (caseOneLambda γ ι i) q j
              (w₀ - w₁, w₀ + w₁) r := by
  classical
  by_cases hqu : q.2 = 0
  · unfold caseOneLambda
    exact aux_caseOne_u0_rho_occurrence_of_package γ hkn ι i j hpositive
      P hP q hqmem hqu ((2 : ℝ) ^ ι.1.1 *
        γ.scales i 1 (j + (geometricDelta γ : ℤ))) (by rfl) w₀ w₁
  · have hqu' : q.2 = 1 := Fin.eq_one_of_ne_zero q.2 hqu
    have hraw := aux_caseOne_m1_orientation_one_rho_occurrence_of_package
      γ hkn ι i j hpositive P hP q hqmem hqu' (caseOneLambda γ ι i j) (by rfl) w₀ w₁
    rcases hP.1 q hqmem with ⟨hq₀, hq₁⟩
    have hq : ∀ s : Fin 2, SpacedSequence (q.1 s) := by
      intro s
      fin_cases s
      · exact hq₀.1
      · exact hq₁.1
    have hslotnonneg (r : Fin 5) : 0 ≤
        aux_caseOneExactSlotTerm (caseOneLambda γ ι i) q j
          (w₀ - w₁, w₀ + w₁) r :=
      aux_caseOneExactSlotTerm_nonneg (caseOneLambda γ ι i)
        (caseOneLambda_spaced γ ι i) q hq j (w₀ - w₁, w₀ + w₁) r
    have hprod : 0 ≤
        scaledBracketBumpReal (3 / 2 : ℝ)
          (Real.sqrt 2 * caseOneLambda γ ι i j) (Real.sqrt 2 * w₀) *
          scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (Real.sqrt 2 * w₁) := by
      rw [aux_caseOne_m1_slot_zero (caseOneLambda γ ι i) q j w₀ w₁ hqu']
      exact hslotnonneg 0
    have hpad :
        scaledBracketBumpReal (3 / 2 : ℝ)
          (Real.sqrt 2 * caseOneLambda γ ι i j) (Real.sqrt 2 * w₀) *
          scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (Real.sqrt 2 * w₁) ≤
          ∑ r : Fin 5,
            aux_caseOneExactSlotTerm (caseOneLambda γ ι i) q j
              (w₀ - w₁, w₀ + w₁) r := by
      rw [aux_caseOne_m1_slot_zero (caseOneLambda γ ι i) q j w₀ w₁ hqu']
      exact Finset.single_le_sum (fun r _ => hslotnonneg r) (Finset.mem_univ 0)
    have hstd : 0 ≤ C_standardBumpPropertiesTilde 0 2 := by
      rw [show C_standardBumpPropertiesTilde 0 2 = (2 : ℝ) ^ (18 : ℕ) by
        norm_num [C_standardBumpPropertiesTilde]]
      positivity
    have hA : 0 ≤ Real.pi * C_standardBumpPropertiesTilde 0 2 *
        C_meanFourScaleGaussianKernel 2 *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) := by
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by positivity) hstd)
          aux_caseOne_meanFour_nonneg)
        (Real.rpow_nonneg (by norm_num) _)
    have hK : 0 ≤ max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
        (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
          C_twoBumpEstimate (3 / 2) (3 / 2)) := by
      exact (add_nonneg aux_caseOne_twoBump_nonneg (by norm_num)).trans
        (le_max_left _ _)
    have hscalar : 4 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) ≤
        32 * max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
          (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
            C_twoBumpEstimate (3 / 2) (3 / 2)) := by
      calc
        4 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) ≤
            4 * max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
              (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
                C_twoBumpEstimate (3 / 2) (3 / 2)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
        _ ≤ 32 * max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
              (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
                C_twoBumpEstimate (3 / 2) (3 / 2)) := by nlinarith
    have hcoef :
        (4 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
          C_meanFourScaleGaussianKernel 2 *
          (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) ≤
        (32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
          C_meanFourScaleGaussianKernel 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2)) := by
      calc
        _ = (Real.pi * C_standardBumpPropertiesTilde 0 2 *
            C_meanFourScaleGaussianKernel 2 *
            Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) *
          (4 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)) := by ring
        _ ≤ (Real.pi * C_standardBumpPropertiesTilde 0 2 *
            C_meanFourScaleGaussianKernel 2 *
            Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) *
          (32 * max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2))) :=
          mul_le_mul_of_nonneg_left hscalar hA
        _ = _ := by ring
    have hDnonneg : 0 ≤
        (32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
          C_meanFourScaleGaussianKernel 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2)) := by
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hstd)
            aux_caseOne_meanFour_nonneg)
          (Real.rpow_nonneg (by norm_num) _)) hK
    calc
      _ ≤ (4 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
          C_meanFourScaleGaussianKernel 2 *
          (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ)
            (Real.sqrt 2 * caseOneLambda γ ι i j) (Real.sqrt 2 * w₀) *
            scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (Real.sqrt 2 * w₁)) := hraw
      _ ≤ ((32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
          C_meanFourScaleGaussianKernel 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2))) *
          (scaledBracketBumpReal (3 / 2 : ℝ)
            (Real.sqrt 2 * caseOneLambda γ ι i j) (Real.sqrt 2 * w₀) *
            scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (Real.sqrt 2 * w₁)) :=
        mul_le_mul_of_nonneg_right hcoef hprod
      _ ≤ _ := mul_le_mul_of_nonneg_left hpad hDnonneg
end Auto
