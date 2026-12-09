-- Prove2me | Definitions.hex_e2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanCountConstantEqUnscaledMainConstantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanCountConstantEqUnscaledMainConstantStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T18:51:16.938013+00:00
-- url     : https://prove2.me/theorems/e20161d0-f564-5cb3-886d-10867c62e85a
-- title:
--   Mean Count Constant Eq Unscaled Main Constant Statement
-- statement:
--   Definitions and structural lemmas for Mean Count Constant Eq Unscaled Main Constant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeanCountConstantEqUnscaledMainConstantStatement.lean

import Mathlib
import Definitions.hex_15.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanCountConstantEqUnscaledMainConstant
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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


