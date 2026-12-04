-- Prove2me | Definitions.hex_28.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentConjIffOfUnitriangularIsometryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentConjIffOfUnitriangularIsometryStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:54:40.126642+00:00
-- url     : https://prove2.me/theorems/28830ad7-17e6-56c6-9c36-5de493a36ad3
-- title:
--   Rational Unipotent Conj Iff Of Unitriangular Isometry Statement
-- statement:
--   Definitions and structural lemmas for Rational Unipotent Conj Iff Of Unitriangular Isometry Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalUnipotentConjIffOfUnitriangularIsometryStatement.lean

import Mathlib
import Definitions.hex_c2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentConjIffOfUnitriangularIsometry
import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_50.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipot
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


