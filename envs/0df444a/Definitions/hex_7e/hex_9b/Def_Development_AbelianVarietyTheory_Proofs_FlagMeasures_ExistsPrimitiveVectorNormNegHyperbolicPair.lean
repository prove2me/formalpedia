-- Prove2me | Definitions.hex_7e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimitiveVectorNormNegHyperbolicPair
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimitiveVectorNormNegHyperbolicPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:13:51.314902+00:00
-- url     : https://prove2.me/theorems/7e9b63bd-1629-42ee-be72-dba53915438a
-- title:
--   Exists Primitive Vector Norm Neg Hyperbolic Pair
-- statement:
--   Definitions and structural lemmas for Exists Primitive Vector Norm Neg Hyperbolic Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPrimitiveVectorNormNegHyperbolicPair.lean

import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_09.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIdealCoprimeConjMulEqSpanSingletonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
namespace GlobalTheory.HypPrimVec
section
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
end
end GlobalTheory.HypPrimVec


