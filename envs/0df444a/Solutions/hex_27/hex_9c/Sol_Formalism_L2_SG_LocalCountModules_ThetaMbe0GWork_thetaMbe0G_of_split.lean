-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thetaMbe0G_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:44:09.075929+00:00
-- url     : https://prove2.me/submissions/dbebe7ac-9707-4aac-bacd-a9a08c48c14e

import Definitions.hex_09.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ThetaMbe0GOfSplitDu
import Definitions.hex_0d.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_HatZSecondProjTranspose
import Definitions.hex_77.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_StepLiftG
import Definitions.hex_d2.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ThetaMbe0GOfSplit
import Theorems.hex_4f.hex_e4.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_stepDu_of_lift
import Theorems.hex_39.hex_52.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_stepLiftG
import Theorems.hex_ae.hex_a4.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_thetaMbe0G_of_split_du


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (hS : StepSplit) {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E) (r n : ℕ) : ThetaMbe0 M r n true :=
  thetaMbe0G_of_split_du hS (stepDu_of_lift stepLiftG) M r n
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
