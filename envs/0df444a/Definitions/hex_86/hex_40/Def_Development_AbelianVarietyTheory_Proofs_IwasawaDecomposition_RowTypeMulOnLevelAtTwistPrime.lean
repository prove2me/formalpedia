-- Prove2me | Definitions.hex_86.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnLevelAtTwistPrime
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnLevelAtTwistPrime
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:45:08.278961+00:00
-- url     : https://prove2.me/theorems/8640765f-45ff-52c0-94de-48e5f7168464
-- title:
--   Row Type Mul On Level At Twist Prime
-- statement:
--   Definitions and structural lemmas for Row Type Mul On Level At Twist Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnLevelAtTwistPrime.lean

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
namespace GlobalTheory.TwistRowMul
open GlobalTheory.TwistRowType
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
end GlobalTheory.TwistRowMul
end


