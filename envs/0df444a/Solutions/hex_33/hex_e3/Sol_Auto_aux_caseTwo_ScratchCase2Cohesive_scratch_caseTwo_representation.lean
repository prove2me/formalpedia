-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:27.750143+00:00
-- url     : https://prove2.me/submissions/3753756a-c7fc-4aa5-a254-0d66c04cfd5f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_23.hex_2c.Thm_Auto_aux_caseTwo_scratch_primitive_Iic_bound
public import Theorems.hex_6f.hex_2c.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_iic_primitive_integration_by_parts_of_bounds
public import Theorems.hex_29.hex_91.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_hMultiplier_fderiv_translate_negDiagonal
public import Theorems.hex_b5.hex_f5.Thm_Auto_aux_caseTwo_scratch_nMultiplierRho_negative_decay_bound_collapsed
public import Theorems.hex_b6.hex_22.Thm_Auto_aux_caseTwo_scratch_nMultiplierRho_negative_integral_zero
public import Theorems.hex_c6.hex_4c.Thm_Auto_aux_caseTwo_scratch_scale_mul_scaledBracketBump_le_one
public import Theorems.hex_a3.hex_be.Thm_Auto_aux_caseTwo_scratch_caseTwo_representation_from_parts
public import Theorems.hex_a5.hex_26.Thm_Auto_aux_caseTwo_scratch_caseTwo_primitive_fderiv_integrable
public import Theorems.hex_10.hex_fd.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoPrimitive_continuous
public import Theorems.hex_7b.hex_18.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_scaledBracketBump_le_inv
public import Theorems.hex_51.hex_4e.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_translate_negDiagonal_differentiable
public import Theorems.hex_cf.hex_a1.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_primitive_occurrence_integrable_at
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_d7.hex_48.Thm_Auto_aux_hMultiplier_diagonal_translate_integrable
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_27.hex_d2.Thm_Auto_nMultiplierRho_memW0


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
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) (hnegative : ι.1.1 < 0)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P) :
    nMultiplier γ hkn ι i j v = ∫ p : ℝ,
      scratch_caseTwoPrimitive γ hkn ι i j p *
        aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p) := by
  let rho : ℝ → ℝ := nMultiplierRho γ hkn ι i j
  let R : ℝ → ℝ := scratch_caseTwoPrimitive γ hkn ι i j
  let g : ℝ → ℝ := fun p => hMultiplier γ i j (v.1 - p, v.2 - p)
  let lam : ℝ := scratch_caseTwoLambda γ ι i j
  let A : ℝ := 3 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3
  have hlam : 0 < lam := by
    dsimp [lam, scratch_caseTwoLambda]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hA : 0 ≤ A := by
    dsimp [A]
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
    positivity
  have hrhoCont : Continuous rho := by
    simpa [rho] using (nMultiplierRho_memW0 γ hkn ι i j).1
  have hrhoInt : Integrable rho := by
    simpa [rho] using Auto.aux_memW0_integrable_of_addHaar
      (nMultiplierRho_memW0 γ hkn ι i j)
  have hg : ∀ p : ℝ, DifferentiableAt ℝ g p := by
    intro p
    simpa [g] using scratch_caseTwo_translate_negDiagonal_differentiable γ i j v p
  have hgint : Integrable g := by
    simpa [g] using aux_hMultiplier_diagonal_translate_integrable γ i j v
  have hrhoDecay (p : ℝ) : |rho p| ≤ A * scaledBracketBump 3 lam p := by
    have hzero : ι.1.1 ≠ 0 := ne_of_lt hnegative
    simpa [rho, A, lam, scratch_caseTwoLambda, mul_assoc] using
      scratch_nMultiplierRho_negative_decay_bound_collapsed γ hkn ι i j hzero hnegative p
  have hrhoBound (p : ℝ) : |rho p| ≤ A * lam⁻¹ := by
    calc
      |rho p| ≤ A * scaledBracketBump 3 lam p := hrhoDecay p
      _ ≤ A * lam⁻¹ :=
        mul_le_mul_of_nonneg_left (scratch_caseTwo_scaledBracketBump_le_inv 3 lam p hlam) hA
  have hRBound (p : ℝ) : |∫ q : ℝ in Set.Iic p, rho q| ≤ A / 2 := by
    have hraw : |∫ q : ℝ in Set.Iic p, rho q| ≤
        (A / 2) * lam * scaledBracketBump 2 lam p := by
      have hzero : ι.1.1 ≠ 0 := ne_of_lt hnegative
      have htail := scratch_primitive_Iic_bound A lam hA hlam hrhoInt
        (scratch_nMultiplierRho_negative_integral_zero γ hkn ι i j hzero hnegative)
        hrhoDecay p
      exact htail
    have hhalf : 0 ≤ A / 2 := by positivity
    calc
      |∫ q : ℝ in Set.Iic p, rho q| ≤
          (A / 2) * lam * scaledBracketBump 2 lam p := hraw
      _ = (A / 2) * (lam * scaledBracketBump 2 lam p) := by ring
      _ ≤ (A / 2) * 1 :=
        mul_le_mul_of_nonneg_left
          (scratch_scale_mul_scaledBracketBump_le_one 2 lam p hlam) hhalf
      _ = A / 2 := by ring
  have hfderiv : ∀ p : ℝ,
      fderiv ℝ g p 1 =
        -aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p) := by
    intro p
    simpa [g] using ScratchCase2Fourier.hMultiplier_fderiv_translate_negDiagonal γ i j v p
  have hint : ∀ q ∈ P, Integrable (fun p : ℝ => |R p| *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) := by
    intro q hq
    simpa [R] using scratch_caseTwo_primitive_occurrence_integrable_at γ hkn ι i j
      hnegative P hP q hq v
  have hprimitiveDeriv : Integrable (fun p : ℝ => R p * fderiv ℝ g p 1) := by
    simpa [R, g] using scratch_caseTwo_primitive_fderiv_integrable γ i j v P hP R
      (by simpa [R] using scratch_caseTwoPrimitive_continuous γ hkn ι i j) hfderiv hint
  have hparts := ScratchCase2Fourier.iic_primitive_integration_by_parts_of_bounds rho g
    hrhoCont hrhoInt hg hgint (A * lam⁻¹) (A / 2) hrhoBound hRBound hprimitiveDeriv
  apply scratch_caseTwo_representation_from_parts γ hkn ι i j v rho R hparts hfderiv
  rfl
end Auto.aux_caseTwo.ScratchCase2Cohesive
