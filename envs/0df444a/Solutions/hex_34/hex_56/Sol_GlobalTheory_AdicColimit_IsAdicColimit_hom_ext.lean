-- Prove2me | solution 1 for GlobalTheory.AdicColimit.IsAdicColimit.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:02:39.227712+00:00
-- url     : https://prove2.me/submissions/4f328cc1-0a88-4d01-ad2c-78cf034835c5

import Theorems.hex_30.hex_c3.Thm_P2M_GlobalTheory_AdicColimit_thickMap___b1d818a36ff7
import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AdicColimit
variable {R : Type} [CommRing R] (I : Ideal R)
variable {I}
namespace GlobalTheory.AdicColimit
namespace IsAdicColimit
theorem _root_.solution {T : Over (Spec (CommRingCat.of R))} (h : IsAdicColimit I T) {X : Scheme.{0}}
    {g g' : T.left ⟶ X} (e : ∀ e, thickι I e T ≫ g = thickι I e T ≫ g') : g = g' :=
  (h X (fun e => thickι I e T ≫ g') fun e => (reassoc_of% @P2M_GlobalTheory_AdicColimit_thickMap___b1d818a36ff7) I e T g').unique e fun _ => rfl
end IsAdicColimit
end GlobalTheory.AdicColimit
