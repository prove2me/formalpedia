-- Prove2me | Definitions.hex_4c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameFactorsLocalUnitsAlmostAll
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameFactorsLocalUnitsAlmostAll
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:11:56.639337+00:00
-- url     : https://prove2.me/theorems/4cade6af-74eb-54fa-9216-105543b5e814
-- title:
--   Frame Factors Local Units Almost All
-- statement:
--   Definitions and structural lemmas for Frame Factors Local Units Almost All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameFactorsLocalUnitsAlmostAll.lean

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped nonZeroDivisors
namespace GlobalTheory.FrameFactorUnit
open Formalism.MainNotions.S.LocNG IsDedekindDomain
open scoped nonZeroDivisors
variable {D : D7}
end GlobalTheory.FrameFactorUnit


