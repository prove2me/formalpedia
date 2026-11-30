-- Prove2me | solution 1 for GlobalTheory.RatPointConn.of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T16:30:12.444153+00:00
-- url     : https://prove2.me/submissions/c16c1f33-ccf1-4cd8-810a-68a5162d759a

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfRatPoint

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.RatPointConn
universe u
namespace GlobalTheory.RatPointConn
theorem _root_.solution {A G U Z : Scheme.{u}} {φ : A ⟶ G} {f : A ⟶ U} {g : G ⟶ Z} {j : U ⟶ Z}
    [Surjective j] (h : IsPullback φ f g j) [GeometricallyConnected f] :
    GeometricallyConnected g := by
  refine ⟨fun K _ y W p q hW => ?_⟩
  obtain ⟨w⟩ : Nonempty ↥(pullback j y) :=
    ((pullback.snd j y).surjective (Classical.arbitrary _)).nonempty
  let r := (pullback j y).fromSpecResidueField w
  let a := r ≫ pullback.fst j y
  let b := r ≫ pullback.snd j y
  have hab : a ≫ j = b ≫ y := by simp [a, b, pullback.condition]
  have H : IsPullback (pullback.fst q b ≫ p) (pullback.snd q b) g (b ≫ y) :=
    (IsPullback.of_hasPullback q b).paste_horiz hW
  rw [← hab] at H
  have H' := IsPullback.of_right' H h
  have : ConnectedSpace ↥(pullback q b) :=
    GeometricallyConnected.geometrically_connectedSpace (f := f) a _ _ H'
  have hb : Surjective b := ⟨fun a => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  exact (pullback.fst q b).surjective.connectedSpace (pullback.fst q b).continuous
end GlobalTheory.RatPointConn
