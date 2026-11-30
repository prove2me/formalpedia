-- Prove2me | solution 1 for Formalism.L2.Pj.countQAtSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:33:27.328932+00:00
-- url     : https://prove2.me/submissions/d6213590-e08c-452b-bdb2-ed28e9910ca0

import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_8b.hex_76.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountB
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Theorems.hex_e5.hex_4f.Thm_Formalism_L2_Pj_formsEvR_inc
import Theorems.hex_80.hex_61.Thm_Formalism_L2_Pj_CurveLoc_countQAt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
  (hT : GenFromTest (T.Q.Xo j) T.Q.c hG)
namespace Formalism.L2.Pj
theorem _root_.solution : CountQAtSt h j hj hG hT := by
  intro ka wL wF G S g0 la hH Z
  obtain ⟨k₀, hk₀, htr⟩ := hH.2.1.2 Z
  exact CurveLoc.countQAt_of (recPlus h j hj) la G.N G.w (formsEvR j hG hT Z)
    (fun i => evC hG Z ((G.w i : (recB h.toLawsCore).Cusp j wL) : T.R j))
    (fun i => formsEvR_inc h j hj hG hT Z wL (G.w i)) ⟨k₀, hk₀, le_of_eq htr⟩
end Formalism.L2.Pj
