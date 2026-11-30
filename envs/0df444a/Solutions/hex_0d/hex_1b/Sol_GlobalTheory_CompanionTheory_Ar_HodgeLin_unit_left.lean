-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeLin.unit_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:26.512165+00:00
-- url     : https://prove2.me/submissions/60c446e2-0c16-44d1-b9bb-058b9abb35aa

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_36.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentSpaceEquivHolUnif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeLin
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {z : Spec (CommRingCat.of ℂ) ⟶ X}
  {A : Over (Sp ℂ)} [GrpObj A] {φ : A.left ⟶ G.left}
namespace GlobalTheory.CompanionTheory.Ar.HodgeLin
theorem _root_.solution (hp : IsGrpPullback A G z φ) : η[A].left ≫ φ = (1 : Over.mk z ⟶ G).left := by
  have e := map_one (LiePull.pts hp (T := 𝟙_ (Over (Sp ℂ))) (g := z) (Category.id_comp z))
  have e' := congrArg (fun q => q.left) e
  have h1 : (1 : 𝟙_ (Over (Sp ℂ)) ⟶ A) = η[A] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  rw [h1] at e'
  exact e'
end GlobalTheory.CompanionTheory.Ar.HodgeLin
