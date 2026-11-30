-- Prove2me | Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T08:23:36.923874+00:00
-- url     : https://prove2.me/theorems/be97522c-8b86-53d7-acb2-5e7f436fe731
-- title:
--   Pol Countable And Tangent Ext
-- statement:
--   Definitions and structural lemmas for Pol Countable And Tangent Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PolCountableAndTangentExt.lean

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.HomDescent
section Complex
end Complex
section Algebra
variable {k : Type} [Field k] {R S B : Type} [CommRing R] [CommRing S] [CommRing B] [Algebra k R] [Algebra k S]
  [Algebra k B]
end Algebra
section Geometry
open GlobalTheory.Spread
variable {k : Type} [CommRing k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {B : Type} [CommRing B] [Algebra k B] {X : Scheme.{0}} (p : X ⟶ Sp k)
def ptBC (t : Sp B ⟶ X) (ht : t ≫ p = spMap (algebraMap k B)) (R : Type) [CommRing R] [Algebra k R] :
    Sp (R ⊗[k] B) ⟶ pullback p (spMap (algebraMap k R)) :=
  pullback.lift (spMap (Algebra.TensorProduct.includeRight : B →ₐ[k] R ⊗[k] B).toRingHom ≫ t)
    (spMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] B).toRingHom)
    (by rw [Category.assoc, ht, spMap_algHom_comp, spMap_algHom_comp])
theorem spMap_comp {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] (f : R₁ →+* R₂) (g : R₂ →+* R₃) :
    spMap g ≫ spMap f = spMap (g.comp f) := by
  rw [← Spec.map_comp]; rfl
end Geometry
section Tangent
open GlobalTheory.Spread
variable {k : Type} [CommRing k] {C : Type} [CommRing C] [Algebra k C] {A A' : Over (Sp k)} [GrpObj A] [GrpObj A']
theorem tangent_over (v : epsR C ⟶ (Over.pullback (spMap (algebraMap k C))).obj A) :
    (v.left ≫ pullback.fst _ _) ≫ A.hom = spMap (algebraMap k (DualNumber C)) := by
  have h : v.left ≫ pullback.snd _ _ = spMap (algebraMap C (DualNumber C)) := Over.w v
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  erw [h]
  rw [spMap_comp, ← IsScalarTower.algebraMap_eq]
end Tangent
end GlobalTheory.HomDescent
namespace GlobalTheory
open HomDescent Spread
end GlobalTheory


