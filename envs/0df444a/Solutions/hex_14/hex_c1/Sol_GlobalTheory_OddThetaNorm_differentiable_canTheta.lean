-- Prove2me | solution 1 for GlobalTheory.OddThetaNorm.differentiable_canTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:34:05.402507+00:00
-- url     : https://prove2.me/submissions/4e497719-c39c-4d69-a137-ca075a44becf

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Theorems.hex_16.hex_0e.Thm_GlobalTheory_OddThetaNorm_differentiable_oddTheta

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
theorem _root_.solution (a : ℂ) (τ : ℍ) : Differentiable ℂ (canTheta a τ) := by
  have := differentiable_oddTheta τ
  unfold canTheta
  fun_prop
end GlobalTheory.OddThetaNorm
