-- Prove2me | solution 1 for GlobalTheory.TorusExt.qkAct_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:45:21.887229+00:00
-- url     : https://prove2.me/submissions/0bb91d33-045b-42c9-99f8-b01ce9234d14

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_TorusExt_qk_ext
import Theorems.hex_04.hex_17.Thm_GlobalTheory_TorusExt_gtAct_iff_eq_gtSmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable (hB : D.TauBimult) {k : ℕ}
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] (hG : GlobalFnsSt) (oa : D.OAct O)
namespace GlobalTheory.TorusExt
theorem _root_.solution (a : O) (p p' : QkPt D F k) : QkAct oa a p p' ↔ QkPt.Equiv D F (qkSmul hB hG oa a p) p' :=
  ⟨fun ⟨q, hy, hg, he⟩ => (qk_ext hy ((gtAct_iff_eq_gtSmul hG oa _ _ _).1 hg) : q = qkSmul hB hG oa a p) ▸ he,
    fun h => ⟨_, rfl, gtAct_gtSmul hG oa _ _, h⟩⟩
end GlobalTheory.TorusExt
