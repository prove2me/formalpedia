-- Prove2me | solution 1 for CVQKD.Resolution.ballMultiplier_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:24.016512+00:00
-- url     : https://prove2.me/submissions/df5c7341-68f2-4cb9-9f8d-46f8968e3c3a

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_5e.hex_8e.Thm_CVQKD_Resolution_ballMap_denominator
import Theorems.hex_87.hex_e9.Thm_CVQKD_Resolution_mixed_det_ne_zero

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open Matrix ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator CVQKD.Resolution
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem det_ballMap_denominator (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    (1 - A.conjTranspose * ballMap A Z).det =
      (normalizingDeterminant A : ℂ) * (1 - A.conjTranspose * Z).det⁻¹ := by
  rw [ballMap_denominator A Z hA hZ, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hQ : (rightRoot A).det * (rightRoot A).det = (normalizingDeterminant A : ℂ) := by
    rw [← Matrix.det_mul, rightRoot_mul_self A hA]
    dsimp [rightDefect]
    rw [Matrix.det_one_sub_mul_comm]
    exact det_one_sub_self_mul_conjTranspose A
  rw [← hQ]
  ring
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open Matrix ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    ballMultiplier n A (ballMap A Z) * ballMultiplier n A Z = 1 := by
  have hD : (normalizingDeterminant A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (normalizingDeterminant_pos_of_mem hA).ne'
  have hdet := mixed_det_ne_zero A Z hA hZ
  have hC : (((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) : ℂ) ^ 2 =
      (normalizingDeterminant A : ℂ)^n := by
    rw [← Complex.ofReal_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul,
      Real.sq_sqrt (normalizingDeterminant_pos_of_mem hA).le, Complex.ofReal_pow]
  unfold ballMultiplier
  rw [det_ballMap_denominator A Z hA hZ]
  calc
    _ = (((Real.sqrt (normalizingDeterminant A)) ^ n : ℝ) : ℂ)^2 *
        ((normalizingDeterminant A : ℂ) * (1 - A.conjTranspose * Z).det⁻¹)⁻¹ ^ n *
        (1 - A.conjTranspose * Z).det⁻¹ ^ n := by ring
    _ = _ := by
      rw [hC]
      simp only [mul_pow, _root_.mul_inv_rev, inv_inv, inv_pow]
      field_simp [hD, hdet]
