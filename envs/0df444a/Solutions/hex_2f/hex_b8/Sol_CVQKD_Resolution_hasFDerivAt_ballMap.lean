-- Prove2me | solution 1 for CVQKD.Resolution.hasFDerivAt_ballMap
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:27.295085+00:00
-- url     : https://prove2.me/submissions/87a8650c-1365-4219-a63d-2b43feb1d15d

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_4f.hex_ee.Thm_CVQKD_Resolution_mixed_isUnit
import Theorems.hex_fd.hex_32.Thm_CVQKD_Resolution_one_sub_mul_conjTranspose_isUnit

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open Matrix ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator CVQKD.Resolution
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem mixed_resolvent_identity (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    1 + Z * (1 - A.conjTranspose * Z)⁻¹ * A.conjTranspose =
      (1 - Z * A.conjTranspose)⁻¹ := by
  let := (mixed_isUnit A Z hA hZ).invertible
  let := (one_sub_mul_conjTranspose_isUnit Z A hZ hA).invertible
  have h := inverse_intertwining (1 - Z * A.conjTranspose) (1 - A.conjTranspose * Z) Z
    (one_sub_mul_conjTranspose_isUnit Z A hZ hA) (mixed_isUnit A Z hA hZ)
    (by noncomm_ring)
  rw [← h]
  have hi := Matrix.inv_mul_of_invertible (1 - Z * A.conjTranspose)
  rw [mul_sub, mul_one, ← mul_assoc] at hi
  exact (eq_add_of_sub_eq hi).symm
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open Matrix ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    HasFDerivAt (ballMap A) (ballMapDeriv A Z) Z := by
  have hU := ((hasFDerivAt_id (𝕜 := ℂ) Z).const_mul A.conjTranspose).const_sub 1
  have hi := (hasFDerivAt_matrix_inverse (1 - A.conjTranspose * Z)
    (mixed_isUnit A Z hA hZ)).comp Z hU
  have hp := ((((hasFDerivAt_id (𝕜 := ℂ) Z).const_mul (leftRoot A)).mul' hi).mul_const'
    (rightRoot A)).const_sub A
  convert! hp using 1
  ext H : 1
  simp only [ballMapDeriv, _root_.neg_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.mulLeftRight_apply, Function.comp_apply, id_eq,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    neg_mul, mul_neg, neg_neg]
  have h := mixed_resolvent_identity A Z hA hZ
  rw [← h]
  noncomm_ring
