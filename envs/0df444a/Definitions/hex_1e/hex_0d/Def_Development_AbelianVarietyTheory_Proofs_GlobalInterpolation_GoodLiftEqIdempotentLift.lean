-- Prove2me | Definitions.hex_1e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftEqIdempotentLift
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftEqIdempotentLift
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:01.937941+00:00
-- url     : https://prove2.me/theorems/1e0d4c1b-db7b-40e9-ad5c-228830b5c601
-- title:
--   Good Lift Eq Idempotent Lift
-- statement:
--   Definitions and structural lemmas for Good Lift Eq Idempotent Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GoodLiftEqIdempotentLift.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOne
import Definitions.hex_1f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate
namespace GlobalTheory.MomN.GoodLift
open GlobalTheory.MomOne.LiftChange
variable {g : ℕ} {q : ℕ} [Fact q.Prime]
end GlobalTheory.MomN.GoodLift
namespace GlobalTheory.MomN
open GlobalTheory.MomOne.LiftChange GlobalTheory.MomN.GoodLift
open scoped ComplexOrder
end GlobalTheory.MomN


