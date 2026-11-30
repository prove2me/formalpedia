-- Prove2me | Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:40:45.891555+00:00
-- url     : https://prove2.me/theorems/c02602b5-8805-51bd-a0c7-a1401aa1ae61
-- title:
--   One Le Prod Real
-- statement:
--   Definitions and structural lemmas for One Le Prod Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeProdReal.lean

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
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
namespace GlobalTheory.LoopC.Partner
section Count
open Formalism.MainNotions.S.Cnt GlobalTheory.Mass
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Count
end GlobalTheory.LoopC.Partner


