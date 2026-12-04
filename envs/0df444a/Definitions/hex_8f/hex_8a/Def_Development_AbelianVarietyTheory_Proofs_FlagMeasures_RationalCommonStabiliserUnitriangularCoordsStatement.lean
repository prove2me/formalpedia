-- Prove2me | Definitions.hex_8f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalCommonStabiliserUnitriangularCoordsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalCommonStabiliserUnitriangularCoordsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:13:47.660031+00:00
-- url     : https://prove2.me/theorems/8f8ac530-dd08-5954-b547-a60b222266c4
-- title:
--   Rational Common Stabiliser Unitriangular Coords Statement
-- statement:
--   Definitions and structural lemmas for Rational Common Stabiliser Unitriangular Coords Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalCommonStabiliserUnitriangularCoordsStatement.lean

import Mathlib
import Definitions.hex_46.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalCommonStabiliserUnitriangularCoords
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


