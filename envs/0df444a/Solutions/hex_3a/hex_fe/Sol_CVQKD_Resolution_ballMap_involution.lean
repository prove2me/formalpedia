-- Prove2me | solution 1 for CVQKD.Resolution.ballMap_involution
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:33.352126+00:00
-- url     : https://prove2.me/submissions/a3e4254e-a73d-431a-bfbe-bb03e604b170

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_5e.hex_8e.Thm_CVQKD_Resolution_ballMap_denominator
import Theorems.hex_93.hex_3a.Thm_CVQKD_Resolution_ballMap_mem_matrixBall
import Theorems.hex_66.hex_ab.Thm_CVQKD_Resolution_leftRoot_intertwining
import Theorems.hex_4f.hex_ee.Thm_CVQKD_Resolution_mixed_isUnit

noncomputable section

section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem ballMap_right_cleared (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    leftRoot A * ballMap A Z * (rightRoot A)⁻¹ * (1 - A.conjTranspose * Z) = A - Z := by
  let := (leftRoot_isUnit A hA).invertible
  let := (rightRoot_isUnit A hA).invertible
  let := (mixed_isUnit A Z hA hZ).invertible
  let U := 1 - A.conjTranspose * Z
  have hP := leftRoot_mul_self A hA
  change leftRoot A * (A - leftRoot A * Z * U⁻¹ * rightRoot A) *
    (rightRoot A)⁻¹ * U = A - Z
  calc
    _ = (leftRoot A * A) * (rightRoot A)⁻¹ * U -
        (leftRoot A * leftRoot A) * Z * U⁻¹ * rightRoot A * (rightRoot A)⁻¹ * U := by
      noncomm_ring
    _ = A * U - leftDefect A * Z := by
      rw [leftRoot_intertwining A hA, hP]
      simp only [mul_assoc, Matrix.mul_inv_cancel_left_of_invertible,
        Matrix.inv_mul_of_invertible, mul_one]
    _ = _ := by dsimp [U, leftDefect]; noncomm_ring

private theorem ballMap_fractional (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    ballMap A Z = (leftRoot A)⁻¹ * (A - Z) * (1 - A.conjTranspose * Z)⁻¹ * rightRoot A := by
  let := (leftRoot_isUnit A hA).invertible
  let := (rightRoot_isUnit A hA).invertible
  let := (mixed_isUnit A Z hA hZ).invertible
  have h := ballMap_right_cleared A Z hA hZ
  have h' := congrArg (fun W => (leftRoot A)⁻¹ * W *
    (1 - A.conjTranspose * Z)⁻¹ * rightRoot A) h
  simpa only [mul_assoc, Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible,
    Matrix.inv_mul_cancel_left_of_invertible, mul_one, one_mul] using h'

private theorem ballMap_denominator_inv (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    (1 - A.conjTranspose * ballMap A Z)⁻¹ =
      (rightRoot A)⁻¹ * (1 - A.conjTranspose * Z) * (rightRoot A)⁻¹ := by
  let := (mixed_isUnit A Z hA hZ).invertible
  rw [ballMap_denominator A Z hA hZ, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_inv_of_invertible]
  simp only [mul_assoc]
end CVQKD.Resolution
end

open Matrix
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) : ballMap A (ballMap A Z) = Z := by
  let := (leftRoot_isUnit A hA).invertible
  let := (rightRoot_isUnit A hA).invertible
  let := (mixed_isUnit A Z hA hZ).invertible
  rw [ballMap_fractional A (ballMap A Z) hA (ballMap_mem_matrixBall A Z hA hZ),
    ballMap_denominator_inv A Z hA hZ]
  conv_lhs => arg 1; arg 1; arg 2; unfold ballMap
  simp only [sub_sub_cancel, mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
    Matrix.mul_inv_cancel_left_of_invertible, Matrix.inv_mul_of_invertible,
    mul_one]
