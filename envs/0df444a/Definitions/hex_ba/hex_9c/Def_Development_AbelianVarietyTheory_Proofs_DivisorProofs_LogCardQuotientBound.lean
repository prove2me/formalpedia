-- Prove2me | Definitions.hex_ba.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCardQuotientBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCardQuotientBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:36:09.377907+00:00
-- url     : https://prove2.me/theorems/ba9c6f19-01ca-5bf3-900d-48b8e8a371ea
-- title:
--   Log Card Quotient Bound
-- statement:
--   Definitions and structural lemmas for Log Card Quotient Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCardQuotientBound.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_c0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyAdicIntegralSpanClosedMulStar
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicTensorExistsRationalAddIntegralMulStatement
import Definitions.hex_88.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisIffExistsIntegralMultipleStatement
import Definitions.hex_fb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorLocalizedIntegersIdealInFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.AdicSpan
end GlobalTheory.AdicSpan


