-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeLin.isTangent_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:12:03.319959+00:00
-- url     : https://prove2.me/submissions/81441e24-09b9-465e-a48d-7845e9bf3367

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_36.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentSpaceEquivHolUnif
import Theorems.hex_0d.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLin_unit_left
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeLin
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {z : Spec (CommRingCat.of ℂ) ⟶ X}
  {A : Over (Sp ℂ)} [GrpObj A] {φ : A.left ⟶ G.left}
namespace GlobalTheory.CompanionTheory.Ar.HodgeLin
theorem _root_.solution (hp : IsGrpPullback A G z φ) (x : epsR ℂ ⟶ A) :
    IsTangent x ↔ IsTanAt G z (tanEquiv hp x) := by
  unfold IsTangent IsTanAt
  constructor
  · intro t
    rw [← unit_left hp, ← t, Category.assoc]
    rfl
  · intro t
    apply hp.1.hom_ext
    · rw [Category.assoc, unit_left hp, ← t]
      rfl
    · have e : (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫
          CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom = 𝟙 _ := by
        ext r
        simp
      have e' := congrArg Spec.map e
      simp only [Spec.map_comp, Spec.map_id] at e'
      have hx : x.left ≫ A.hom = spMap (algebraMap ℂ (DualNumber ℂ)) := Over.w x
      have h0 : η[A].left ≫ A.hom = 𝟙 _ := Over.w η[A]
      rw [Category.assoc, hx, h0]
      exact e'
end GlobalTheory.CompanionTheory.Ar.HodgeLin
