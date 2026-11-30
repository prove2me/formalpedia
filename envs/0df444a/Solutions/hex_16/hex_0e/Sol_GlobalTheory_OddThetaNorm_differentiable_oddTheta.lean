-- Prove2me | solution 1 for GlobalTheory.OddThetaNorm.differentiable_oddTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:21:07.811487+00:00
-- url     : https://prove2.me/submissions/b26ec7a4-a8d4-41ef-88f4-737caad4a2f3

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_53.hex_88.Thm_GlobalTheory_JacobiDeriv_thetaChar_half_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators UpperHalfPlane Real Pointwise
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.OddThetaNorm
namespace GlobalTheory.OddThetaNorm
theorem _root_.solution (τ : ℍ) : Differentiable ℂ (oddTheta τ) := by
  have : oddTheta τ = fun z => Complex.exp (π * Complex.I * (τ / 4 + z + 1 / 2)) *
      jacobiTheta₂ (z + (τ + 1) / 2) τ := funext fun z => JacobiDeriv.thetaChar_half_half τ z
  rw [this]
  refine Differentiable.mul (by fun_prop) fun z => ?_
  exact ((hasDerivAt_jacobiTheta₂_fst (z + (τ + 1) / 2) τ.im_pos).comp_add_const z _).differentiableAt
end GlobalTheory.OddThetaNorm
