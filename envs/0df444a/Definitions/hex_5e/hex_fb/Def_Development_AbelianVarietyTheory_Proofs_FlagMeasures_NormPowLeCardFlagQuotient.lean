-- Prove2me | Definitions.hex_5e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPowLeCardFlagQuotient
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPowLeCardFlagQuotient
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:59:51.799093+00:00
-- url     : https://prove2.me/theorems/5efb74a4-7583-5f56-81a4-402cac02bff9
-- title:
--   Norm Pow Le Card Flag Quotient
-- statement:
--   Definitions and structural lemmas for Norm Pow Le Card Flag Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPowLeCardFlagQuotient.lean

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
namespace GlobalTheory.LoopC.AdmissibleOrder
open GlobalTheory.LoopC.Partner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V}
end GlobalTheory.LoopC.AdmissibleOrder


