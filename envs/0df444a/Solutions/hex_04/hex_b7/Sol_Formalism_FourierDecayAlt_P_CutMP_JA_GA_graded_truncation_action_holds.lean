-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.GA.graded_truncation_action_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:49:43.384462+00:00
-- url     : https://prove2.me/submissions/288f3b7c-1ed8-4302-9790-927d10d8a6a4

import Definitions.hex_61.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGCut
import Definitions.hex_67.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjCut
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_51.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGACutGraded
import Theorems.hex_b5.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_gcut_graded
import Theorems.hex_1a.hex_dd.Thm_Formalism_FourierDecayAlt_P_JCTx6_Lev0_isCutG_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.GA
namespace Formalism.FourierDecayAlt.P.CutMP.JA.GA
theorem _root_.solution : GACutGraded := by
  refine ⟨2, by norm_num, ?_⟩
  intro k r Wp Wq _ _ _ _ _ _ Bs χ₀ hχ ε A Bg F hε hBg hF hFg
  obtain ⟨δ, -, hcut, -⟩ := Formalism.FourierDecayAlt.P.JCTx6.Lev0.isCutG_div hχ hε
  exact Formalism.FourierDecayAlt.P.CutMP.JA.gcut_graded Bs.z Bs.z' (fun x => χ₀ (x / ε)) (δ * ε) hcut
    (by linarith) hF hFg
end Formalism.FourierDecayAlt.P.CutMP.JA.GA
