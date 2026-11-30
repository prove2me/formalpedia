-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_outer_raw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:40.517905+00:00
-- url     : https://prove2.me/submissions/936580e5-af12-41f2-8000-3d7bd559619a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_20.hex_2b.Thm_Auto_aux_C_hKernelEstimateGaussianDomination_nonneg
public import Theorems.hex_68.hex_20.Thm_Auto_aux_caseThree_scratch_caseThree_nMultiplierRho_decay_bound
public import Theorems.hex_37.hex_09.Thm_Auto_aux_caseThree_scratch_caseThree_continuous_scaledBracketBump
public import Theorems.hex_a9.hex_6d.Thm_Auto_aux_caseThree_scratch_caseThree_weighted_kernel_integrable
public import Theorems.hex_63.hex_e5.Thm_Auto_aux_caseThree_scratch_caseThree_HPackage_explicit
public import Theorems.hex_10.hex_c4.Thm_Auto_aux_caseThree_scratch_caseThree_finite_multiset_integral_bridge
public import Theorems.hex_cd.hex_16.Thm_Auto_aux_caseThree_scratch_caseThree_fourScale_nonneg
public import Theorems.hex_92.hex_19.Thm_Auto_aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv
public import Theorems.hex_d7.hex_48.Thm_Auto_aux_hMultiplier_diagonal_translate_integrable
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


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
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) (hzero : ι.1.1 = 0) :
    |nMultiplier γ hkn ι i j v| ≤
      (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
        C_hKernelEstimateGaussianDomination *
        ((aux_hKernelGaussianMultiset γ i).map fun q =>
          ∫ p : ℝ,
            (scaledBracketBump 2 (γ.scales i 1 (j + ι.1.2 - 1)) p +
              scaledBracketBump 2 (γ.scales i 1 (j + ι.1.2)) p) *
              aux_kernelBracketProduct q j (v.1 - p, v.2 - p)).sum := by
  let lamMinus : ℝ := γ.scales i 1 (j + ι.1.2 - 1)
  let lamPlus : ℝ := γ.scales i 1 (j + ι.1.2)
  let A : ℝ := C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2
  let rho : ℝ → ℝ := fun p =>
    scaledBracketBump 2 lamMinus p + scaledBracketBump 2 lamPlus p
  let H : ℝ → ℝ := fun p => |hMultiplier γ i j (v.1 - p, v.2 - p)|
  let P : Multiset (SequencePair × Fin 2) := aux_hKernelGaussianMultiset γ i
  let B : (SequencePair × Fin 2) → ℝ → ℝ := fun q p =>
    aux_kernelBracketProduct q j (v.1 - p, v.2 - p)
  have hlamMinus : 0 < lamMinus := by
    dsimp [lamMinus]
    exact (γ.scales_spaced i 1 _).1
  have hlamPlus : 0 < lamPlus := by
    dsimp [lamPlus]
    exact (γ.scales_spaced i 1 _).1
  have hA : 0 ≤ A := by
    dsimp [A]
    have hstd : 0 ≤ C_standardBumpPropertiesTilde 0 2 := by
      rw [show C_standardBumpPropertiesTilde 0 2 = (2 : ℝ) ^ (18 : ℕ) by
        norm_num [C_standardBumpPropertiesTilde]]
      positivity
    exact mul_nonneg hstd scratch_caseThree_fourScale_nonneg
  have hrhoNonneg (p : ℝ) : 0 ≤ rho p := by
    dsimp [rho]
    exact add_nonneg (aux_scaledBracketBump_nonneg 2 hlamMinus _)
      (aux_scaledBracketBump_nonneg 2 hlamPlus _)
  have hdecay (p : ℝ) : |nMultiplierRho γ hkn ι i j p| ≤ A * rho p := by
    simpa [A, rho, lamMinus, lamPlus] using
      scratch_caseThree_nMultiplierRho_decay_bound γ hkn ι i j hzero p
  have hP : aux_HKernelGaussianBound γ i P := by
    simpa [P] using scratch_caseThree_HPackage_explicit γ i
  have hint : ∀ q ∈ P, Integrable (fun p : ℝ => rho p * B q p) := by
    intro q hq
    rcases hP.1 q hq with ⟨hq₀, hq₁⟩
    have hminus := scratch_caseThree_weighted_kernel_integrable q j v lamMinus hq₀.1 hq₁.1
      hlamMinus
    have hplus := scratch_caseThree_weighted_kernel_integrable q j v lamPlus hq₀.1 hq₁.1
      hlamPlus
    have heq : (fun p : ℝ => rho p * B q p) =
        (fun p : ℝ =>
          scaledBracketBump 2 lamMinus p * aux_kernelBracketProduct q j (v.1 - p, v.2 - p) +
          scaledBracketBump 2 lamPlus p * aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) := by
      funext p
      simp [rho, B, add_mul]
    rw [heq]
    exact hminus.add hplus
  have hHbound (p : ℝ) : H p ≤ C_hKernelEstimateGaussianDomination *
      (P.map fun q => B q p).sum := by
    dsimp [H, B]
    exact hP.2.2 (v.1 - p, v.2 - p) j
  have hbridge := scratch_caseThree_finite_multiset_integral_bridge P
    C_hKernelEstimateGaussianDomination rho H B
    aux_C_hKernelEstimateGaussianDomination_nonneg hrhoNonneg (fun p => abs_nonneg _)
    hHbound hint
  have hrhoCont : Continuous rho := by
    dsimp [rho]
    exact (scratch_caseThree_continuous_scaledBracketBump 2 lamMinus).add
      (scratch_caseThree_continuous_scaledBracketBump 2 lamPlus)
  have hM : 0 ≤ lamMinus⁻¹ + lamPlus⁻¹ :=
    add_nonneg (inv_nonneg.mpr hlamMinus.le) (inv_nonneg.mpr hlamPlus.le)
  have hrhoBound (p : ℝ) : rho p ≤ lamMinus⁻¹ + lamPlus⁻¹ := by
    dsimp [rho]
    exact add_le_add
      (aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv hlamMinus)
      (aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv hlamPlus)
  have hHint : Integrable H := by
    simpa [H, Real.norm_eq_abs] using
      (aux_hMultiplier_diagonal_translate_integrable γ i j v).norm
  have hRHint : Integrable (fun p : ℝ => rho p * H p) := by
    have h := hHint.mul_bdd (c := lamMinus⁻¹ + lamPlus⁻¹)
      hrhoCont.aestronglyMeasurable (by
        filter_upwards [] with p
        rw [Real.norm_eq_abs, abs_of_nonneg (hrhoNonneg p)]
        exact hrhoBound p)
    simpa [mul_comm] using h
  have hactualMajor (p : ℝ) :
      |hMultiplier γ i j (v.1 - p, v.2 - p) * nMultiplierRho γ hkn ι i j p| ≤
        A * (rho p * H p) := by
    have h := mul_le_mul_of_nonneg_left (hdecay p)
      (abs_nonneg (hMultiplier γ i j (v.1 - p, v.2 - p)))
    change H p * |nMultiplierRho γ hkn ι i j p| ≤ H p * (A * rho p) at h
    calc
      |hMultiplier γ i j (v.1 - p, v.2 - p) * nMultiplierRho γ hkn ι i j p| =
          H p * |nMultiplierRho γ hkn ι i j p| := by
        simp [H, abs_mul]
      _ ≤ H p * (A * rho p) := h
      _ = A * (rho p * H p) := by ring
  have hmajorInt : Integrable (fun p : ℝ => A * (rho p * H p)) :=
    hRHint.const_mul A
  change |∫ p : ℝ,
    hMultiplier γ i j (v.1 - p, v.2 - p) * nMultiplierRho γ hkn ι i j p| ≤ _
  calc
    |∫ p : ℝ,
        hMultiplier γ i j (v.1 - p, v.2 - p) * nMultiplierRho γ hkn ι i j p| ≤
        ∫ p : ℝ, |hMultiplier γ i j (v.1 - p, v.2 - p) *
          nMultiplierRho γ hkn ι i j p| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ p : ℝ, A * (rho p * H p) :=
      integral_mono_of_nonneg (ae_of_all _ (fun p => abs_nonneg _)) hmajorInt
        (ae_of_all _ hactualMajor)
    _ = A * (∫ p : ℝ, rho p * H p) := by rw [integral_const_mul]
    _ ≤ A *
        (C_hKernelEstimateGaussianDomination *
          (P.map fun q => ∫ p : ℝ, rho p * B q p).sum) :=
      mul_le_mul_of_nonneg_left hbridge hA
    _ = (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
        C_hKernelEstimateGaussianDomination *
        ((aux_hKernelGaussianMultiset γ i).map fun q =>
          ∫ p : ℝ,
            (scaledBracketBump 2 (γ.scales i 1 (j + ι.1.2 - 1)) p +
              scaledBracketBump 2 (γ.scales i 1 (j + ι.1.2)) p) *
              aux_kernelBracketProduct q j (v.1 - p, v.2 - p)).sum := by
      simp only [A, P, rho, B, lamMinus, lamPlus]
      ring
end Auto.aux_caseThree
