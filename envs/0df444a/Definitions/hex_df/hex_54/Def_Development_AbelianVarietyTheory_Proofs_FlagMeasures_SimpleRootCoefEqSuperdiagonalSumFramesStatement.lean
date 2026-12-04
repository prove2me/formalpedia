-- Prove2me | Definitions.hex_df.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimpleRootCoefEqSuperdiagonalSumFramesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimpleRootCoefEqSuperdiagonalSumFramesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:18:01.759158+00:00
-- url     : https://prove2.me/theorems/df54dc88-450d-5bf2-8277-82ca3e5e697e
-- title:
--   Simple Root Coef Eq Superdiagonal Sum Frames Statement
-- statement:
--   Definitions and structural lemmas for Simple Root Coef Eq Superdiagonal Sum Frames Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SimpleRootCoefEqSuperdiagonalSumFramesStatement.lean

import Mathlib
import Definitions.hex_85.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimpleRootCoefEqSuperdiagonalSumFrames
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


