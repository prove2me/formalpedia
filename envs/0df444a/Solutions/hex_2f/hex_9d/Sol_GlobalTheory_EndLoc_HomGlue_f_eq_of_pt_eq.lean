-- Prove2me | solution 1 for GlobalTheory.EndLoc.HomGlue.f_eq_of_pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:02:31.321426+00:00
-- url     : https://prove2.me/submissions/a5fb4e71-25a2-4993-9853-06cb0c9b12b4

import Mathlib
import Definitions.hex_c4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfGroupPullbackDataBase
import Definitions.hex_6b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc GlobalTheory.EndLoc.HomGlue
namespace GlobalTheory.EndLoc.HomGlue
theorem _root_.solution {S : Scheme.{0}} {A B : Over S} [GrpObj A] [GrpObj B] {L : LB A.left} {M : LB B.left}
    {Z Y : Scheme.{0}} {x x' : Pt A B L M Z} (h : x = x') (p : Y ⟶ pullback A.hom x.t)
    (q : Y ⟶ pullback A.hom x'.t) (h1 : p ≫ pullback.fst _ _ = q ≫ pullback.fst _ _)
    (h2 : p ≫ pullback.snd _ _ = q ≫ pullback.snd _ _) : p ≫ x.f = q ≫ x'.f := by
  subst h
  rw [pullback.hom_ext h1 h2]
end GlobalTheory.EndLoc.HomGlue
