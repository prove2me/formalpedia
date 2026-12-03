-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_charpoly_lmul_eq_minpoly_pow_f21ab24edec7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:48.204196+00:00
-- url     : https://prove2.me/submissions/8528a45e-e9d5-4b4e-b57d-48dbfa92866c

import Mathlib
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift
import Theorems.hex_25.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_charpoly_blockDiagonal_8f4aca35a560

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
theorem _root_.solution {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (x : L) :
    LinearMap.charpoly (Algebra.lmul K L x) = minpoly K x ^ Module.finrank (IntermediateField.adjoin K {x}) L := by
  classical
  have hx : IsIntegral K x := .of_finite K x
  let pb := IntermediateField.adjoin.powerBasis hx
  let c := Module.Free.chooseBasis (IntermediateField.adjoin K {x}) L
  let bc := pb.basis.smulTower c
  rw [← LinearMap.charpoly_toMatrix _ bc]
  have h1 : (LinearMap.toMatrix bc bc) (Algebra.lmul K L x) = Algebra.leftMulMatrix bc x :=
    Algebra.toMatrix_lmul_eq bc x
  have h2 : Algebra.leftMulMatrix bc x =
      Matrix.blockDiagonal fun _ => Algebra.leftMulMatrix pb.basis pb.gen := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    exact Algebra.smulTower_leftMulMatrix_algebraMap pb.basis c (IntermediateField.AdjoinSimple.gen K x)
  rw [h1, h2, charpoly_blockDiagonal, Finset.prod_const, Finset.card_univ, charpoly_leftMulMatrix,
    IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, Module.finrank_eq_card_chooseBasisIndex]
end GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
