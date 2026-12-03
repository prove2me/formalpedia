-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.gs_secOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:20:04.388948+00:00
-- url     : https://prove2.me/submissions/788abac5-085b-4e9e-8987-3c98eb3c2f76

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace GlobalTheory.ThetaUnit
theorem _root_.solution {V : X.Opens} {s : ∀ j, Γ(X, V ⊓ L.U j)} (hs : s ∈ secOn L V) {Z : Scheme.{0}} (r : Z ⟶ X) (z : Z)
    {j j' : L.ι} (hV : r z ∈ V) (h : r z ∈ L.U j) (h' : r z ∈ L.U j') :
    gs r z _ (s j) = (gm r z (L.U j ⊓ L.U j') (L.g j j')).val * gs r z _ (s j') := by
  have hm : r z ∈ V ⊓ L.U j ⊓ L.U j' := ⟨⟨hV, h⟩, h'⟩
  have e := congrArg (gs r z _) (hs j j')
  rwa [gs_res _ z _ hm, gs_mul _ z _ hm, gs_res _ z _ hm, gs_res _ z _ hm,
    gs_unit _ z (L.U j ⊓ L.U j') ⟨h, h'⟩] at e
end GlobalTheory.ThetaUnit
