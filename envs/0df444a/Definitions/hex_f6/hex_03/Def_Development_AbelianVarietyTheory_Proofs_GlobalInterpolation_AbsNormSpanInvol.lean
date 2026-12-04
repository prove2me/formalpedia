-- Prove2me | Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:55:36.64688+00:00
-- url     : https://prove2.me/theorems/f60376f9-3530-5874-976a-21308c0bc5ae
-- title:
--   Abs Norm Span Invol
-- statement:
--   Definitions and structural lemmas for Abs Norm Span Invol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AbsNormSpanInvol.lean

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
namespace GlobalTheory.SplitUnram
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.SplitUnram


