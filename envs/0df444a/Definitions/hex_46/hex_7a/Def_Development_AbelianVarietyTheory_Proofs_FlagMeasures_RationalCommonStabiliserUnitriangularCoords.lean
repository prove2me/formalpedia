-- Prove2me | Definitions.hex_46.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalCommonStabiliserUnitriangularCoords
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalCommonStabiliserUnitriangularCoords
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:43:50.132033+00:00
-- url     : https://prove2.me/theorems/467ab575-018c-5122-8b32-2ceeb886807c
-- title:
--   Rational Common Stabiliser Unitriangular Coords
-- statement:
--   Definitions and structural lemmas for Rational Common Stabiliser Unitriangular Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalCommonStabiliserUnitriangularCoords.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_dc.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianStabiliserRationalUnitriangularPairsStatement
import Definitions.hex_cc.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularStabilizerPointMatrixBlockDiagonalStatement
import Definitions.hex_9f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalFrameStabilizerActsUnitriangularStatement
import Definitions.hex_cd.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalCommonStabiliserEqOneOfFixesSecondFrameStatement
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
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
namespace GlobalTheory.HL.StCoord
end GlobalTheory.HL.StCoord


