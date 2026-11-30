-- Prove2me | Definitions.hex_e7.hex_1f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_WhitCuspOfSegCuspGeneric
-- name    : CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_WhitCuspOfSegCuspGeneric
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:08:10.92385+00:00
-- url     : https://prove2.me/theorems/e71f7fde-19a9-5185-966b-1101b9113178
-- title:
--   Whit Cusp Of Seg Cusp Generic
-- statement:
--   Definitions and structural lemmas for Whit Cusp Of Seg Cusp Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/WhittakerModels/WhitCuspOfSegCuspGeneric.lean

import Mathlib
import Definitions.hex_6e.hex_c7.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_WhitLeOneOfDict
import Definitions.hex_50.hex_09.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_UnipBEqUnipotent
import Definitions.hex_71.hex_e3.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_RankDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
namespace CompanionTheory.rg.gu.whit
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end CompanionTheory.rg.gu.whit


