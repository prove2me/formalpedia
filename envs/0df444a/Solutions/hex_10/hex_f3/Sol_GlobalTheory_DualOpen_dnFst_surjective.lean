-- Prove2me | solution 1 for GlobalTheory.DualOpen.dnFst_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:38:34.555199+00:00
-- url     : https://prove2.me/submissions/8c2b28db-8788-494f-95ef-d5212baa98e0

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualOpen
variable {S : Scheme.{0}}
variable (A : Over S) [GrpObj A] {U : Over S} (M : LB (A ⊗ U).left)
variable {A M}
namespace GlobalTheory.DualOpen
theorem _root_.solution (k : Type) [CommRing k] : Function.Surjective (dnFst k) :=
  fun x ↦ ⟨TrivSqZeroExt.inl x, rfl⟩
end GlobalTheory.DualOpen
