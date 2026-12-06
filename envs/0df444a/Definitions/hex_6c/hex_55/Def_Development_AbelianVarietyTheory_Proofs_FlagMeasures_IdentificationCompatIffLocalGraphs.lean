-- Prove2me | Definitions.hex_6c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdentificationCompatIffLocalGraphs
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdentificationCompatIffLocalGraphs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:43:22.001481+00:00
-- url     : https://prove2.me/theorems/6c556dee-3b33-5c83-adea-b1f83274d7ec
-- title:
--   Identification Compat Iff Local Graphs
-- statement:
--   Definitions and structural lemmas for Identification Compat Iff Local Graphs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IdentificationCompatIffLocalGraphs.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_b6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdentificationCompatPassesToLocalCongruenceStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_f5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinatesStatement
import Definitions.hex_2a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalThetaGraphRationalIsometryMovedLatticeStatement
import Definitions.hex_bc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PulledLocalGraphsEqIffIdentificationsCompatibleStatement
import Definitions.hex_a6.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalCompatibilityOfLocalIdentificationsStatement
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
namespace GlobalTheory.IotaGraph
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
end GlobalTheory.IotaGraph


