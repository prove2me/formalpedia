-- Prove2me | solution 1 for CVQKD.Resolution.weightedDensity_ballMap_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:58.488481+00:00
-- url     : https://prove2.me/submissions/4389e301-7fbf-41e8-b69c-942d010897ed

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_af.hex_78.Thm_CVQKD_Resolution_abs_det_matrixSandwichCLM_real
import Theorems.hex_ca.hex_ad.Thm_CVQKD_Resolution_ballMap_defect

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open Matrix ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator CVQKD.Resolution
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem normalizingDeterminant_ballMap (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    normalizingDeterminant (ballMap A Z) = normalizingDeterminant A * normalizingDeterminant Z /
      ‖(1 - A.conjTranspose * Z).det‖ ^ 2 := by
  have h := congrArg Matrix.det (ballMap_defect A Z Z hA hZ hZ)
  have hP : (leftRoot A).det * (leftRoot A).det = (normalizingDeterminant A : ℂ) := by
    rw [← Matrix.det_mul, leftRoot_mul_self A hA]
    exact det_one_sub_self_mul_conjTranspose A
  have hV : (1 - Z * A.conjTranspose).det = (1 - A.conjTranspose * Z).det :=
    Matrix.det_one_sub_mul_comm Z A.conjTranspose
  have hW : (1 - A * Z.conjTranspose).det = star ((1 - A.conjTranspose * Z).det) := by
    rw [← Matrix.det_conjTranspose]
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
    exact Matrix.det_one_sub_mul_comm A Z.conjTranspose
  simp only [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    hV, hW, det_one_sub_self_mul_conjTranspose] at h
  change (normalizingDeterminant (ballMap A Z) : ℂ) =
    (leftRoot A).det * (1 - A.conjTranspose * Z).det⁻¹ *
      (normalizingDeterminant Z : ℂ) * (star (1 - A.conjTranspose * Z).det)⁻¹ *
        (leftRoot A).det at h
  have hnorm : (‖(1 - A.conjTranspose * Z).det‖ ^ 2 : ℝ) =
      Complex.normSq ((1 - A.conjTranspose * Z).det) :=
    (Complex.normSq_eq_norm_sq _).symm
  apply Complex.ofReal_injective
  rw [hnorm]
  push_cast
  rw [← Complex.mul_conj]
  rw [h]
  rw [← hP]
  simp only [div_eq_mul_inv, starRingEnd_apply, _root_.mul_inv_rev]
  ring

private theorem norm_det_leftRoot_sq (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    ‖(leftRoot A).det‖ ^ 2 = normalizingDeterminant A := by
  have h := congrArg (fun T : ParameterMatrix => ‖T.det‖) (leftRoot_mul_self A hA)
  rw [Matrix.det_mul, norm_mul] at h
  change ‖(leftRoot A).det‖ * ‖(leftRoot A).det‖ =
    ‖(1 - A * A.conjTranspose).det‖ at h
  rw [det_one_sub_self_mul_conjTranspose] at h
  change ‖(leftRoot A).det‖ * ‖(leftRoot A).det‖ = ‖(normalizingDeterminant A : ℂ)‖ at h
  simpa only [pow_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (normalizingDeterminant_pos_of_mem hA)] using h

private theorem norm_det_rightRoot_sq (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    ‖(rightRoot A).det‖ ^ 2 = normalizingDeterminant A := by
  have h := norm_det_leftRoot_sq A.conjTranspose ((conjTranspose_mem_matrixBall_iff A).mpr hA)
  simpa only [leftRoot, rightRoot, leftDefect, rightDefect, conjTranspose_conjTranspose,
    normalizingDeterminant_conjTranspose] using h

/-- The real Jacobian is computed from the actual complex derivative by
restriction of scalars, using ordinary entry volume. -/
private theorem abs_det_ballMapDeriv_real (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (_hZ : Z ∈ matrixBall) :
    |((ballMapDeriv A Z).restrictScalars ℝ).det| =
      normalizingDeterminant A ^ 4 / ‖(1 - A.conjTranspose * Z).det‖ ^ 8 := by
  rw [ballMapDeriv_eq_sandwich, abs_det_matrixSandwichCLM_real]
  have hd : (1 - Z * A.conjTranspose).det = (1 - A.conjTranspose * Z).det :=
    Matrix.det_one_sub_mul_comm Z A.conjTranspose
  simp only [Matrix.det_neg, Fintype.card_fin, even_two, Even.neg_pow,
    Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, norm_mul, norm_inv,
    one_pow, one_mul, hd]
  have hP := norm_det_leftRoot_sq A hA
  have hQ := norm_det_rightRoot_sq A hA
  calc
    _ = (‖(leftRoot A).det‖ ^ 2)^2 * (‖(rightRoot A).det‖ ^ 2)^2 /
        ‖(1 - A.conjTranspose * Z).det‖ ^ 8 := by
      simp only [div_eq_mul_inv, inv_pow, mul_pow]
      ring
    _ = _ := by rw [hP, hQ]; ring
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open Matrix ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (hn : 4 ≤ n)
    (A Z : ParameterMatrix) (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    weightedDensity n (ballMap A Z) * |((ballMapDeriv A Z).restrictScalars ℝ).det| =
      weightedDensity n Z * ‖ballMultiplier n A Z‖ ^ 2 := by
  rw [weightedDensity, normalizingDeterminant_ballMap A Z hA hZ,
    abs_det_ballMapDeriv_real A Z hA hZ, norm_ballMultiplier_sq n A Z hA, weightedDensity]
  have hpow : normalizingDeterminant A ^ n =
      normalizingDeterminant A ^ (n - 4) * normalizingDeterminant A ^ 4 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hnorm : (‖(1 - A.conjTranspose * Z).det‖ ^ 2) ^ n =
      (‖(1 - A.conjTranspose * Z).det‖ ^ 2) ^ (n - 4) *
        ‖(1 - A.conjTranspose * Z).det‖ ^ 8 := by
    rw [← show (‖(1 - A.conjTranspose * Z).det‖ ^ 2) ^ 4 =
        ‖(1 - A.conjTranspose * Z).det‖ ^ 8 by ring,
      ← pow_add, Nat.sub_add_cancel hn]
  rw [hpow, hnorm]
  simp only [mul_pow, div_eq_mul_inv, _root_.mul_inv_rev]
  ring
