-- Prove2me | solution 1 for GlobalTheory.IsogenyModel.exists_iso_of_same_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:14:29.696344+00:00
-- url     : https://prove2.me/submissions/1a076057-8e95-4af5-88b5-a04952e4d37a

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_85.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlatOfIsSchemeTheoreticallyDominantOfFractionRing
import Definitions.hex_64.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGrpObjOfFlatClosed
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIdPowEqOneOfIsFiniteOfFlat
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_ef.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodModelOfIsogeny
import Theorems.hex_95.hex_ff.Thm_GlobalTheory_FlatQuotient_epi_of_flat_surjective
import Theorems.hex_85.hex_e5.Thm_GlobalTheory_FlatQuotient_exists_desc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
open GlobalTheory
open GlobalTheory.IsogenyModel
variable {S : Scheme.{0}}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
variable {S : Scheme.{0}}
namespace GlobalTheory.IsogenyModel
namespace _root_.GlobalTheory.IsogenyModel
theorem _root_.solution {G A B Z : Over S} [GrpObj G] [GrpObj A] [GrpObj B]
    (q : G ⟶ A) (f : G ⟶ B) (i : Z ⟶ G) [IsMonHom q] [IsMonHom f] [Flat q.left]
    [Surjective q.left] [QuasiCompact q.left] [Surjective f.left] [IsProper A.hom]
    [IsSeparated B.hom] [IsReduced B.left] (hq : IsPullback i (toUnit Z) q η[A])
    (hf : IsPullback i (toUnit Z) f η[B]) :
    ∃ e : A ≅ B, IsMonHom e.hom ∧ q ≫ e.hom = f := by
  obtain ⟨β, hβ, hqβ⟩ := _root_.GlobalTheory.FlatQuotient.exists_desc q i f hq hf.w
  have htriv : ∀ {X : Over S} (x : X ⟶ A), x ≫ β = 1 → x = 1 := by
    intro X x hx
    have hP := IsPullback.of_hasPullback x q
    have hL := IsPullback.map (Over.forget S) hP
    haveI : Flat (pullback.fst x q).left :=
      MorphismProperty.of_isPullback (P := @Flat) hL.flip (show Flat q.left from inferInstance)
    haveI : Surjective (pullback.fst x q).left :=
      MorphismProperty.of_isPullback (P := @Surjective) hL.flip
        (show Surjective q.left from inferInstance)
    haveI : Epi (pullback.fst x q) := _root_.GlobalTheory.FlatQuotient.epi_of_flat_surjective _
    have hg : pullback.snd x q ≫ f = toUnit _ ≫ η[B] := by
      rw [← hqβ, ← Category.assoc, ← pullback.condition, Category.assoc, hx, Hom.one_def,
        ← Category.assoc, toUnit_unique (pullback.fst x q ≫ toUnit X) (toUnit _)]
    have hgq : pullback.snd x q ≫ q = toUnit _ ≫ η[A] := by
      rw [← hf.lift_fst _ _ hg, Category.assoc, hq.w, ← Category.assoc,
        toUnit_unique (hf.lift _ _ hg ≫ toUnit Z) (toUnit _)]
    rw [← cancel_epi (pullback.fst x q), pullback.condition, hgq, Hom.one_def, ← Category.assoc,
      toUnit_unique (pullback.fst x q ≫ toUnit X) (toUnit _)]
  haveI : Mono β := ⟨fun a b hab => by
    have h1 : (a * b⁻¹) ≫ β = 1 := by
      rw [mul_comp, GrpObj.inv_comp, hab, _root_.mul_inv_cancel]
    have h2 := htriv _ h1
    exact (mul_inv_eq_one.mp h2)⟩
  haveI : Surjective (q.left ≫ β.left) := by
    rw [← Over.comp_left, hqβ]; infer_instance
  haveI : Surjective β.left := Surjective.of_comp q.left β.left
  haveI : IsProper (β.left ≫ B.hom) := by rw [Over.w β]; infer_instance
  haveI : IsProper β.left := IsProper.of_comp β.left B.hom
  haveI : IsClosedImmersion β.left :=
    (IsClosedImmersion.iff_isProper_and_mono (f := β.left)).mpr ⟨inferInstance, inferInstance⟩
  haveI : IsIso β.left := isIso_of_isClosedImmersion_of_surjective β.left
  refine ⟨Over.isoMk (asIso β.left) (Over.w β), ?_, ?_⟩
  · have : (Over.isoMk (asIso β.left) (Over.w β)).hom = β := by ext1; rfl
    rw [this]; exact hβ
  · have : (Over.isoMk (asIso β.left) (Over.w β)).hom = β := by ext1; rfl
    rw [this]; exact hqβ
end _root_.GlobalTheory.IsogenyModel
end GlobalTheory.IsogenyModel
