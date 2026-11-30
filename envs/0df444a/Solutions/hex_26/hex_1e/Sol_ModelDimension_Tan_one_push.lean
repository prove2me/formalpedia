-- Prove2me | solution 1 for ModelDimension.Tan.one_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:33:39.486677+00:00
-- url     : https://prove2.me/submissions/4e3da369-8287-4715-a6e7-5d94111f4ae9

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
variable {S₁ S₂ S₃ : Scheme.{0}} {G₁ : Over S₁} {G₂ : Over S₂} {G₃ : Over S₃} [GrpObj G₁] [GrpObj G₂] [GrpObj G₃]
  {O : Type} {a₁ : O → (G₁ ⟶ G₁)} {a₂ : O → (G₂ ⟶ G₂)} {a₃ : O → (G₃ ⟶ G₃)}
  {x₁ : Spec (CommRingCat.of R) ⟶ S₁} {x₂ : Spec (CommRingCat.of R) ⟶ S₂} {x₃ : Spec (CommRingCat.of R) ⟶ S₃}
variable {f : S₁ ⟶ S₂} {φ : G₁.left ⟶ G₂.left}
namespace ModelDimension.Tan
theorem _root_.solution (h : IsGrpPullback G₁ G₂ f φ) {Z : Scheme.{0}} {a : Z ⟶ S₁} {b : Z ⟶ S₂} (hab : a ≫ f = b) :
    (1 : Over.mk b ⟶ G₂).left = (1 : Over.mk a ⟶ G₁).left ≫ φ := by
  subst hab
  exact (congrArg (fun z => z.left) (map_one (pushHom h (Over.mk a)))).symm
end ModelDimension.Tan
