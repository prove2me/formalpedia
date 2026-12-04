-- Prove2me | Definitions.hex_42.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderCompletionSurjectiveFromIntegralAdeles
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderCompletionSurjectiveFromIntegralAdeles
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:22:55.566239+00:00
-- url     : https://prove2.me/theorems/4265cb6f-fcb2-5405-ae5e-506cac55cff6
-- title:
--   Local Order Completion Surjective From Integral Adeles
-- statement:
--   Definitions and structural lemmas for Local Order Completion Surjective From Integral Adeles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderCompletionSurjectiveFromIntegralAdeles.lean

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_0c.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulMemIntA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.OrdLift
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.OrdLift
end


