-- Prove2me | solution 1 for GlobalTheory.TorusExt.qkSmul_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:21:00.515457+00:00
-- url     : https://prove2.me/submissions/a2eaa082-493f-4101-91a8-6167add8c40e

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Theorems.hex_79.hex_64.Thm_GlobalTheory_TorusExt_iota_smul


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
theorem _root_.solution (a : O) {p q : QkPt D F k} (h : QkPt.Equiv D F p q) :
    QkPt.Equiv D F (qkSmul hB hG oa a p) (qkSmul hB hG oa a q) := by
  obtain ⟨z, hy, hg⟩ := (equiv_iff hB _ _).1 h
  refine (equiv_iff hB _ _).2 ⟨a • z, ?_, ?_⟩
  · show a • q.y = a • p.y + k • a • z
    rw [hy, smul_add, smul_comm a k z]
  · show gtSmul hG oa a q.g = gtSmul hG oa a p.g + iota hB F (a • z)
    rw [hg, gtSmul_add, iota_smul hG oa]
end GlobalTheory.TorusExt
