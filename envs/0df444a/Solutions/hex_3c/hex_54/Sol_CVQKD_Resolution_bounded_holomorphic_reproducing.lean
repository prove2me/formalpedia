-- Prove2me | solution 1 for CVQKD.Resolution.bounded_holomorphic_reproducing
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:46.360694+00:00
-- url     : https://prove2.me/submissions/7d4f1bae-671b-46f8-8c60-0bcdbfe1f603

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_fa.hex_c0.Thm_CVQKD_Resolution_ballMap_image
import Theorems.hex_ba.hex_1e.Thm_CVQKD_Resolution_ballMap_injOn
import Theorems.hex_3a.hex_fe.Thm_CVQKD_Resolution_ballMap_involution
import Theorems.hex_93.hex_3a.Thm_CVQKD_Resolution_ballMap_mem_matrixBall
import Theorems.hex_33.hex_45.Thm_CVQKD_Resolution_ballMultiplier_cocycle
import Theorems.hex_8a.hex_f5.Thm_CVQKD_Resolution_differentiableOn_ballMap
import Theorems.hex_de.hex_e4.Thm_CVQKD_Resolution_exists_bound_mixed_kernel
import Theorems.hex_46.hex_2d.Thm_CVQKD_Resolution_finite_volume_matrixBall
import Theorems.hex_2f.hex_b8.Thm_CVQKD_Resolution_hasFDerivAt_ballMap
import Theorems.hex_fe.hex_ee.Thm_CVQKD_Resolution_integral_matrixBall_weight_holomorphic
import Theorems.hex_e0.hex_7c.Thm_CVQKD_Resolution_integral_weightedDensity
import Theorems.hex_5d.hex_e1.Thm_CVQKD_Resolution_integral_weightedMeasure
import Theorems.hex_e0.hex_43.Thm_CVQKD_Resolution_measurable_matrix_inverse
import Theorems.hex_87.hex_e9.Thm_CVQKD_Resolution_mixed_det_ne_zero
import Theorems.hex_22.hex_b8.Thm_CVQKD_Resolution_weightedDensity_ballMap_jacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.Compact

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator CVQKD.Resolution
namespace CVQKD.Resolution
open CVQKD.Fock

/-- Ordinary real change of variables with the exact determinant density. -/
private theorem integral_weighted_ballMap (n : ℕ) (hn : 4 ≤ n)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) (f : ParameterMatrix → ℂ) :
    (∫ Z, f Z ∂weightedMeasure n) =
      ∫ Z, ‖ballMultiplier n A Z‖ ^ 2 • f (ballMap A Z) ∂weightedMeasure n := by
  rw [integral_weightedMeasure hn, integral_weightedMeasure hn]
  have h := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure ParameterMatrix) measurableSet_matrixBall
    (fun Z hZ => ((hasFDerivAt_ballMap A Z hA hZ).restrictScalars ℝ).hasFDerivWithinAt)
    (ballMap_injOn A hA) (fun Z => weightedDensity n Z • f Z)
  rw [ballMap_image A hA] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with Z hZ
  rw [smul_smul, smul_smul, mul_comm |((ballMapDeriv A Z).restrictScalars ℝ).det|,
    weightedDensity_ballMap_jacobian n hn A Z hA hZ]

private theorem measurable_ballMap (A : ParameterMatrix) : Measurable (ballMap A) := by
  unfold ballMap
  exact measurable_const.sub (((measurable_const.mul measurable_id).mul
    (measurable_matrix_inverse.comp (measurable_const.sub (measurable_const.mul measurable_id)))).mul
      measurable_const)

private theorem measurable_ballMultiplier (n : ℕ) (A : ParameterMatrix) :
    Measurable (ballMultiplier n A) := by
  unfold ballMultiplier
  exact measurable_const.mul ((continuous_const.sub
    (continuous_const.matrix_mul continuous_id)).matrix_det.measurable.inv.pow_const n)

private theorem differentiable_mixed_determinant (A : ParameterMatrix) :
    Differentiable ℂ (fun Z : ParameterMatrix => (1 - A.conjTranspose * Z).det) := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply]
  fun_prop

private theorem differentiableOn_ballMultiplier (n : ℕ) (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    DifferentiableOn ℂ (ballMultiplier n A) matrixBall := by
  unfold ballMultiplier
  exact (((differentiable_mixed_determinant A).differentiableOn.inv
    (fun Z hZ => mixed_det_ne_zero A Z hA hZ)).pow n).const_mul _

private theorem exists_bound_ballMultiplier (n : ℕ) (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖ballMultiplier n A Z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_mixed_kernel n A hA
  refine ⟨‖((Real.sqrt (normalizingDeterminant A)) ^ n : ℂ)‖ * C, fun Z hZ => ?_⟩
  simp only [ballMultiplier, norm_mul, Complex.ofReal_pow]
  exact mul_le_mul_of_nonneg_left (hC Z hZ) (norm_nonneg _)

private theorem integrableOn_det_weight_of_bounded (m : ℕ) (f : ParameterMatrix → ℂ)
    (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖f Z‖ ≤ C) :
    IntegrableOn (fun Z => normalizingDeterminant Z ^ m • f Z) matrixBall volume := by
  obtain ⟨C, hC⟩ := hbound
  have : IsFiniteMeasure ((volume : Measure ParameterMatrix).restrict matrixBall) :=
    ⟨by simpa using finite_volume_matrixBall⟩
  apply (integrable_const (max C 0)).mono'
    (((continuous_normalizingDeterminant.measurable.pow_const m).smul hf).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with Z hZ
  change ‖normalizingDeterminant Z ^ m • f Z‖ ≤ max C 0
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (pow_nonneg (normalizingDeterminant_pos_of_mem hZ).le m)]
  calc
    _ ≤ 1 * max C 0 := mul_le_mul
      (pow_le_one₀ (normalizingDeterminant_pos_of_mem hZ).le (normalizingDeterminant_le_one hZ))
      ((hC Z hZ).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

private theorem integral_weighted_holomorphic (n : ℕ) (hn : 4 ≤ n)
    (f : ParameterMatrix → ℂ) (hfm : Measurable f)
    (hfd : DifferentiableOn ℂ f matrixBall)
    (hbound : ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖f Z‖ ≤ C) :
    (∫ Z, f Z ∂weightedMeasure n) = f 0 := by
  have h := integral_matrixBall_weight_holomorphic (n - 4) f hfm hfd
    (integrableOn_det_weight_of_bounded (n - 4) f hfm hbound)
  rw [integral_weightedMeasure hn]
  simp only [weightedDensity, mul_smul]
  rw [integral_smul, h, smul_smul]
  have hm : Gaussian.aN n / Real.pi ^ 4 *
      (∫ Z in matrixBall, normalizingDeterminant Z ^ (n - 4)) = 1 := by
    have h := integral_weightedDensity hn
    simpa only [weightedDensity, integral_const_mul] using h
  rw [hm, one_smul]

private theorem ae_matrixBall_weighted (n : ℕ) : ∀ᵐ Z ∂weightedMeasure n, Z ∈ matrixBall := by
  apply (ae_withDensity_iff (continuous_weightedDensity n).measurable.ennreal_ofReal).2
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with Z hZ
  exact fun _ => hZ

private theorem ballMultiplier_norm_sq_cocycle (n : ℕ) (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    ((‖ballMultiplier n A Z‖ ^ 2 : ℝ) : ℂ) * ballMultiplier n A (ballMap A Z) =
      star (ballMultiplier n A Z) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hc := ballMultiplier_cocycle n A Z hA hZ
  calc
    _ = (star (ballMultiplier n A Z)) *
      (ballMultiplier n A (ballMap A Z) * ballMultiplier n A Z) := by
        change _ * star (ballMultiplier n A Z) * _ = _
        ring
    _ = _ := by rw [hc, mul_one]

private theorem conj_ballMultiplier (n : ℕ) (A Z : ParameterMatrix) :
    star (ballMultiplier n A Z) =
      (((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) : ℂ) *
        (1 - Z.conjTranspose * A).det⁻¹ ^ n := by
  have hd : (1 - Z.conjTranspose * A).det = star ((1 - A.conjTranspose * Z).det) := by
    rw [← Matrix.det_conjTranspose]
    simp
  simp only [ballMultiplier, star_mul, star_pow, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, hd]
  ring
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (hn : 4 ≤ n)
    (f : ParameterMatrix → ℂ) (hfm : Measurable f)
    (hfd : DifferentiableOn ℂ f matrixBall)
    (hbound : ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖f Z‖ ≤ C)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (∫ Z, f Z * (1 - Z.conjTranspose * A).det⁻¹ ^ n ∂weightedMeasure n) = f A := by
  let g : ParameterMatrix → ℂ := fun Z => ballMultiplier n A Z * f (ballMap A Z)
  have hgm : Measurable g :=
    (measurable_ballMultiplier n A).mul (hfm.comp (measurable_ballMap A))
  have hgd : DifferentiableOn ℂ g matrixBall :=
    (differentiableOn_ballMultiplier n A hA).mul
      (hfd.comp (differentiableOn_ballMap A hA) (ballMap_mem_matrixBall A · hA))
  have hgb : ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖g Z‖ ≤ C := by
    obtain ⟨Cj, hj⟩ := exists_bound_ballMultiplier n A hA
    obtain ⟨Cf, hf⟩ := hbound
    refine ⟨max Cj 0 * max Cf 0, fun Z hZ => ?_⟩
    rw [show g Z = ballMultiplier n A Z * f (ballMap A Z) from rfl, norm_mul]
    exact mul_le_mul ((hj Z hZ).trans (le_max_left _ _))
      ((hf _ (ballMap_mem_matrixBall A Z hA hZ)).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  have hmean := integral_weighted_holomorphic n hn g hgm hgd hgb
  have hchange := integral_weighted_ballMap n hn A hA g
  have hc : (∫ Z, g Z ∂weightedMeasure n) =
      ∫ Z, star (ballMultiplier n A Z) * f Z ∂weightedMeasure n := by
    rw [hchange]
    apply integral_congr_ae
    filter_upwards [ae_matrixBall_weighted n] with Z hZ
    dsimp [g]
    rw [ballMap_involution A Z hA hZ,
      ← mul_assoc, ballMultiplier_norm_sq_cocycle n A Z hA hZ]
    rfl
  have hc0 : g 0 = (((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) : ℂ) * f A := by
    simp [g, ballMultiplier]
  have hcne : (((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _
      (Real.sqrt_pos.mpr (normalizingDeterminant_pos_of_mem hA)).ne')
  apply mul_left_cancel₀ hcne
  rw [← hc0, ← hmean, hc]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun Z => by dsimp only; rw [conj_ballMultiplier]; ring)
