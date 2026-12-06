-- Prove2me | Definitions.hex_a6.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalCompatibilityOfLocalIdentificationsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalCompatibilityOfLocalIdentificationsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:38:35.432986+00:00
-- url     : https://prove2.me/theorems/a6d381f1-5a40-5b3e-a721-57afe5137ebc
-- title:
--   Rational Compatibility Of Local Identifications Statement
-- statement:
--   Definitions and structural lemmas for Rational Compatibility Of Local Identifications Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalCompatibilityOfLocalIdentificationsStatement.lean

import Mathlib
import Definitions.hex_44.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalCompatibilityOfLocalIdentifications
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


