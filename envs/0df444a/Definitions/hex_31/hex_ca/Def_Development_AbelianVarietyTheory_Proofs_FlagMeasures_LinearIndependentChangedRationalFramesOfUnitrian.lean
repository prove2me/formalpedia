-- Prove2me | Definitions.hex_31.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentChangedRationalFramesOfUnitrian
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentChangedRationalFramesOfUnitrian
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:48:02.319484+00:00
-- url     : https://prove2.me/theorems/31ca82c5-f21b-5d0b-808b-f53f3e1f67af
-- title:
--   Linear Independent Changed Rational Frames Of Unitrian
-- statement:
--   Definitions and structural lemmas for Linear Independent Changed Rational Frames Of Unitrian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LinearIndependentChangedRationalFramesOfUnitrian.lean

import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GenMass
open Formalism.MainNotions.S.Loc
section General
end General
section Main
variable {D : D7}
end Main
section Final
variable {D : D7}
end Final
end GlobalTheory.GenMass


