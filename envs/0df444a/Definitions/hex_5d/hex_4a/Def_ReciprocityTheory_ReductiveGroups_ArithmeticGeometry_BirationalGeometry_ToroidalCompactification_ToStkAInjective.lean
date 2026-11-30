-- Prove2me | Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T07:59:09.179813+00:00
-- url     : https://prove2.me/theorems/5d4a0bd9-3bc6-5962-9eb0-fcee1816041e
-- title:
--   To Stk AInjective
-- statement:
--   Definitions and structural lemmas for To Stk AInjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean

import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
section Local
variable {A : Type} [CommRing A] {X : Scheme.{0}}
def toStkA (z : Sp A) : A →+* (Sp A).presheaf.stalk z :=
  ((Sp A).presheaf.germ ⊤ z trivial).hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
abbrev cpt (A : Type) [CommRing A] [IsLocalRing A] : Sp A := IsLocalRing.closedPoint A
end Local
section GenR
variable {A : Type} [CommRing A] [IsLocalRing A]
variable {B B' B₀ : Scheme.{0}} {M : LB B} {M' : LB B'} {M₀ : LB B₀} {K : Type} [Fintype K] {ε : K → ℤ}
end GenR
section Pulls
variable {X X' Y Y' Y'' : Scheme.{0}}
def pullCongr {L : LB X} {L' : LB X'} {F F' : X' ⟶ X} (h : F = F') (w : LB.Iso L' (L.pull F)) : LB.Iso L' (L.pull F') :=
  h ▸ w
end Pulls
section Thick
end Thick
end ReciprocityTheory.ChartRestriction.G.Geo.Tor


