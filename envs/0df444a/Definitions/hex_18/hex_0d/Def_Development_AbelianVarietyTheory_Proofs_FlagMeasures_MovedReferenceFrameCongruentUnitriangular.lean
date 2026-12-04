-- Prove2me | Definitions.hex_18.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedReferenceFrameCongruentUnitriangular
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedReferenceFrameCongruentUnitriangular
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:16:53.228314+00:00
-- url     : https://prove2.me/theorems/180d80e9-2276-510b-bf3c-e1018609859f
-- title:
--   Moved Reference Frame Congruent Unitriangular
-- statement:
--   Definitions and structural lemmas for Moved Reference Frame Congruent Unitriangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MovedReferenceFrameCongruentUnitriangular.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermFramesCongrModThetaUnitriangularStatement
import Definitions.hex_ac.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovesToGivesIntegralMatricesStatement
import Definitions.hex_16.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalScalarEqOneAtPlaceOverTypePrimesStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaSmulCompletedLatticeIffTypePrimeMulStatement
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameMemRowLatticesOfWordStatement
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalUnitriangularOfLocalCongruenceStatement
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
noncomputable section
namespace GlobalTheory.HL.LocCong
end GlobalTheory.HL.LocCong


