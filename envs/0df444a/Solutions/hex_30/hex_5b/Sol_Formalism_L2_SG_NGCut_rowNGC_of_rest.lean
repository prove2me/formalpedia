-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.rowNGC_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:24:57.201369+00:00
-- url     : https://prove2.me/submissions/5890926a-44ef-42e9-841a-9fa05491ee53

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Theorems.hex_6d.hex_78.Thm_Formalism_L2_SG_NGCut_rowNGC_of_steps
import Theorems.hex_e0.hex_f8.Thm_Formalism_L2_SG_NGCut_sizes_of_hypotheses
import Theorems.hex_4a.hex_c8.Thm_Formalism_L2_SG_NGCut_stepClass_of_equiv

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
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGCut
theorem _root_.solution (hR : PN.RowNGJoint) (hCh : PN.NGChain) (hB : StepConstants) (hE : CorankOneEquivalence) (hN : StepNormals)
    (hP : StepPoints) (hH : StepHeight) (hA : StepAnalytic) : RowNGC := by
  exact rowNGC_of_steps hR hCh hB sizes_of_hypotheses (stepClass_of_equiv hE) hN hP hH hA
end Formalism.L2.SG.NGCut
