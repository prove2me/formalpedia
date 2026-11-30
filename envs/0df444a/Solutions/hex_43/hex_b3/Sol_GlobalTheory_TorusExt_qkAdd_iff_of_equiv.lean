-- Prove2me | solution 1 for GlobalTheory.TorusExt.qkAdd_iff_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:12.04394+00:00
-- url     : https://prove2.me/submissions/43616e32-9633-48ea-8bd6-d47524582a40

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Theorems.hex_c3.hex_e5.Thm_GlobalTheory_TorusExt_qkAdd_iff
import Theorems.hex_10.hex_16.Thm_GlobalTheory_TorusExt_qkAdd_congr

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
include hB
namespace GlobalTheory.TorusExt
theorem _root_.solution {p p' q q' r r' : QkPt D F k} (h : QkPt.Equiv D F p q) (h' : QkPt.Equiv D F p' q')
    (e : QkAdd p p' r) : QkAdd q q' r' ↔ QkPt.Equiv D F r r' := by
  have a := (qkAdd_iff hB _ _ _).1 e
  have c := qkAdd_congr hB h h'
  rw [qkAdd_iff hB]
  exact ⟨fun b => equiv_trans hB (equiv_symm hB a) (equiv_trans hB c b),
    fun b => equiv_trans hB (equiv_symm hB c) (equiv_trans hB a b)⟩
end GlobalTheory.TorusExt
