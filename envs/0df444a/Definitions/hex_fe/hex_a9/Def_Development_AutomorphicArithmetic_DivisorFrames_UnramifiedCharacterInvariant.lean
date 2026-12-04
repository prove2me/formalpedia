-- Prove2me | Definitions.hex_fe.hex_a9.Def_Development_AutomorphicArithmetic_DivisorFrames_UnramifiedCharacterInvariant
-- name    : Development_AutomorphicArithmetic_DivisorFrames_UnramifiedCharacterInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T17:18:45.053344+00:00
-- url     : https://prove2.me/theorems/fea98827-a0b9-54f7-ae33-dccba3f87ae4
-- title:
--   Unramified Character Invariant
-- statement:
--   Definitions and structural lemmas for Unramified Character Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnramifiedCharacterInvariant.lean

import Mathlib
import Definitions.hex_c6.hex_4a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchSz
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlLatCongMove
import Definitions.hex_f0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralDetCharInvertibleMatrixBallMemSubfield
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumInverseOfLatticeDepth
import Definitions.hex_d8.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumRightInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil ValuativeRel GlobalTheory.ConjSize
section
variable {k : Type} [Field k] [ValuativeRel k] {A : Type} [Fintype A] [DecidableEq A]
end


