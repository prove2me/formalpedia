-- Prove2me | solution 1 for GlobalTheory.CurveRecord.evC_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:39:45.474305+00:00
-- url     : https://prove2.me/submissions/279a2c0d-2db5-409f-8c64-eede336ff1fd

import Mathlib
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_17.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FiniteReducedSection
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_f3.hex_dc.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveUnit
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_27.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPoints
import Theorems.hex_b0.hex_af.Thm_GlobalTheory_CurveRecord_ev_ne_zero_of_nonZeroComp
import Theorems.hex_e5.hex_4f.Thm_Formalism_L2_Pj_formsEvR_inc
import Theorems.hex_b7.hex_05.Thm_Formalism_L2_Pj_split_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CurveRecord
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
  (hT : GenFromTest (T.Q.Xo j) T.Q.c hG)
include hT
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.CurveRecord
theorem _root_.solution (hV : GenValInjSt h j hG) (hC : CompSplitSt h j hG) {ka wL wF : WeightFamilies.Wt D j}
    (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (hB : BigAt h j hj hG G) (g0 : (recB h.toLawsCore).Cusp j wF)
    (hg : (recPlus h j hj).NonZeroComp wF g0) (Z : Comp (T.Q.Xo j) T.Q.c) :
    evC hG Z ((g0 : (recB h.toLawsCore).Cusp j wF) : T.R j) ≠ 0 := by
  obtain ⟨k, hk, -⟩ := hB.2 Z
  obtain ⟨g, h1, h2⟩ := split_of h j hj hG hT hC G Z k
  have := ev_ne_zero_of_nonZeroComp (recPlus h j hj) (fun Z : Comp (T.Q.Xo j) T.Q.c => Om Z)
    (fun Z => formsEvR j hG hT Z)
    (fun u F hF => hV u F fun Z => (formsEvR_inc h j hj hG hT Z u F).symm.trans (hF Z)) g0 hg Z g
    (fun h0 => hk ((formsEvR_inc h j hj hG hT Z wL (G.w k)).symm.trans (h1.symm.trans h0))) h2
  exact fun h0 => this ((formsEvR_inc h j hj hG hT Z wF g0).trans h0)
end GlobalTheory.CurveRecord
