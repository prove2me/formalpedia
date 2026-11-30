-- Prove2me | Definitions.hex_1f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardEqPowAndIndexGe
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardEqPowAndIndexGe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-25T05:12:37.416686+00:00
-- url     : https://prove2.me/theorems/1faaf6bf-c68e-5ad1-9d47-e9e14e16e8d5
-- title:
--   Card Eq Pow And Index Ge
-- statement:
--   Definitions and structural lemmas for Card Eq Pow And Index Ge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardEqPowAndIndexGe.lean

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.FiniteModuleOrder
end GlobalTheory.FiniteModuleOrder


