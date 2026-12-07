-- Prove2me | solution 2 for GlobalTheory.NormSum.RepInv.differentiable_subst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:46:26.694332+00:00
-- url     : https://prove2.me/submissions/28c66e5e-0cf6-446c-8e38-83d6251168c2

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_02.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinearStatement
import Definitions.hex_b0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLeStatement
import Definitions.hex_38.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariantStatement
import Definitions.hex_a0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembershipStatement
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RepInv
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ}
theorem solution {a d : ℕ} {G : VC D a d → ℂ} (hG : Differentiable ℂ G)
    (f : VC D a d → VC D a d) (hf : ∀ τ i j, Differentiable ℂ fun z => f z τ i j) :
    Differentiable ℂ fun z => G (f z) := by 
  first | fun_prop | exact differentiable_const _ | exact differentiable_id | exact contDiff_const | exact contDiff_id
