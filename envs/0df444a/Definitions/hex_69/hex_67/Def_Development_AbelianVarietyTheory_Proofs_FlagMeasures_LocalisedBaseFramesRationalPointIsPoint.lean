-- Prove2me | Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRationalPointIsPoint
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRationalPointIsPoint
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:55:06.891157+00:00
-- url     : https://prove2.me/theorems/69677e5a-f084-5608-a71f-7ffe361ccf03
-- title:
--   Localised Base Frames Rational Point Is Point
-- statement:
--   Definitions and structural lemmas for Localised Base Frames Rational Point Is Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalisedBaseFramesRationalPointIsPoint.lean

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_52.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDualVectorsLocalHermitianFrame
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
noncomputable section
namespace GlobalTheory.LocalBlockEntries
open Formalism.L2.SG.Pf.AtPt
end GlobalTheory.LocalBlockEntries
end


