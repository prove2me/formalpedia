-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MainEqPoints.stepPointsG_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:27:51.698119+00:00
-- url     : https://prove2.me/submissions/35dcf623-faec-4e64-8de1-6e01999bd613

import Mathlib
import Definitions.hex_03.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqSteps
import Definitions.hex_13.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockEndMinorsOfCell
import Definitions.hex_f4.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqPoints
import Theorems.hex_43.hex_eb.Thm_Formalism_L2_SG_Pf_MainEqPoints_stepPointsG_of
import Theorems.hex_75.hex_0f.Thm_Formalism_L2_SG_TermOp_Vanish_ooVanish_of
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.NGCut.PtPf
  Formalism.L2.SG.Pf.MainEqSteps
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MainEqPoints
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermOp.Vanish
namespace Formalism.L2.SG.Pf.MainEqPoints
theorem _root_.solution (hA : AvgCore) (hU : GinfUnimod) (hN : NLamNinf) (hC : ChiTrivialC) (hG : PsiInfChar)
    (h1 : RClosedC) (h2 : RODiscreteC) (h3 : RCocompactC) (h4 : NonRelCharC)
    (hAt : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
      (t : Formalism.L2.SG.TermDef.Term D u u' (X.Fu u) (Y.what₂ u)), t.G ≠ 0 → t.relevant → ∃ w, t.atPt w) :
    StepPointsG := by
  refine stepPointsG_of ?_ hAt
  intro D X Y u u'
  unfold Formalism.L2.SG.TermOp.KExpCut.OOVanish
  intro t ht
  exact ooVanish_of hA hU hN hC hG h1 h2 h3 h4 Y t ht
end Formalism.L2.SG.Pf.MainEqPoints
