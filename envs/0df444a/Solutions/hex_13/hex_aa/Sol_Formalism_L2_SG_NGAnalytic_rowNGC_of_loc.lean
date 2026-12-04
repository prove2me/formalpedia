-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.rowNGC_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:37:05.838435+00:00
-- url     : https://prove2.me/submissions/dc81f7f7-497a-4a08-a02e-e1c81e5825fc

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Theorems.hex_ba.hex_c5.Thm_Formalism_L2_SG_NGAnalytic_rowNGC_of_pinned
import Theorems.hex_72.hex_a5.Thm_Formalism_L2_SG_NGAnalytic_stepVanishPinned_of_term
import Theorems.hex_fb.hex_b6.Thm_Formalism_L2_SG_NGAnalytic_stepLocGenPinnedC_of_loc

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
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGAnalytic
theorem _root_.solution (hR : PN.RowNGJoint) (hCh : PN.NGChain) (hX : NondegenerateGramTuple) (hB : StepChoiceConstantsC) (hE : StepPinExists)
    (hT0 : StepTermVanish) (hL : StepLocPinnedC) (hT : StepThmBPinnedC) (hQ : CorankOneEquivalence) (hN : StepNormals)
    (hP : StepPoints) (hO : StepNormOne) : RowNGC := rowNGC_of_pinned hR hCh hX hB hE (stepVanishPinned_of_term hT0) (stepLocGenPinnedC_of_loc hL) hT hQ hN hP hO
end Formalism.L2.SG.NGAnalytic
