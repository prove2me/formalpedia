-- Prove2me | solution 1 for GlobalTheory.ZH.SpanImm.immBy_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:37:37.443562+00:00
-- url     : https://prove2.me/submissions/4096c1c3-4f9b-40f9-b89c-08c0d8fb718a

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionBySectionsOfSpan
import Theorems.hex_95.hex_d4.Thm_GlobalTheory_ZH_SpanImm_closure_eq_top_iff
import Theorems.hex_55.hex_bf.Thm_GlobalTheory_ZH_SpanImm_range_constFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.SpanImm
namespace GlobalTheory.ZH.SpanImm
theorem _root_.solution {k : Type} [CommRing k] {X : Scheme.{0}} (p : X ⟶ Sp k) (H : LB X) {J : Type}
    (s : J → H.Sec) : ImmBy p H s Set.univ ↔ AmpleSpan.EmbedsBy p s := by
  unfold ImmBy AmpleSpan.EmbedsBy
  simp only [Set.mem_univ, iSup_pos, forall_true_left, range_constFn, closure_eq_top_iff]
  rfl
end GlobalTheory.ZH.SpanImm
