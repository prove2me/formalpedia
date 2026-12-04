-- Prove2me | solution 1 for Formalism.L2.SG.Pf.stepClassG_of_liftIota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:32:15.75579+00:00
-- url     : https://prove2.me/submissions/e47636fe-53a6-4f20-8e62-45a24874685c

import Mathlib
import Definitions.hex_03.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqSteps
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_39.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqClass
import Theorems.hex_5e.hex_cc.Thm_Formalism_L2_SG_Pf_MainEqClass_pairOfRowC_of
import Theorems.hex_dd.hex_ec.Thm_Formalism_L2_SG_Pf_stepClassG_of_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.Pf.MainEqCut
  Formalism.L2.SG.Pf.MainEqSteps
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.MainEqClass
namespace Formalism.L2.SG.Pf
theorem _root_.solution (h : LiftIotaEqC) : StepClassG :=
  stepClassG_of_pair (pairOfRowC_of h)
end Formalism.L2.SG.Pf
