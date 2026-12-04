-- Prove2me | solution 1 for Formalism.L2.SG.Pf.rowMainEqC_of_pinned
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:50:30.608764+00:00
-- url     : https://prove2.me/submissions/b9645e2b-68b4-44bd-90e4-2eec6aed3287

import Mathlib
import Definitions.hex_03.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqSteps
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_19.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqAna
import Theorems.hex_e3.hex_bc.Thm_Formalism_L2_SG_Pf_stepAnalyticG_of
import Theorems.hex_2b.hex_66.Thm_Formalism_L2_SG_Pf_stepAnalyticCG_of_pin_vanish_loc_thm
import Theorems.hex_c8.hex_9c.Thm_Formalism_L2_SG_Pf_rowMainEqC_of_steps2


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
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.MainEqAna
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hCh : PN.NGChain) (hC : StepClassG) (hN : StepNormalsG) (hP : StepPointsG)
    (hO : StepNormOneG) (hTi : TieOfCtx) (hB : StepChoiceConstantsC) (hE : StepPinExists) (hV : StepTermVanishG)
    (hL : StepLocGenPinnedG) (hT : StepThmBPinnedG) : RowMainEqC :=
  rowMainEqC_of_steps2 hCh hC hN hP hO (stepAnalyticG_of hTi hB (stepAnalyticCG_of_pin_vanish_loc_thm hE hV hL hT))
end Formalism.L2.SG.Pf
