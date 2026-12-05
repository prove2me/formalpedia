-- Prove2me | Definitions.hex_59.hex_90.Def_WeilConjectures_Etale_SplitCoversHeavy
-- name    : WeilConjectures_Etale_SplitCoversHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:34:29.882506+00:00
-- url     : https://prove2.me/theorems/59906b9f-0468-574e-bbc9-25acc0b2c953
-- title:
--   Pushforward and extension by zero along a split cover
-- statement:
--   For a split cover $\pi:Y\to X$ with sections $\sigma_k$: $\pi_!H\simeq\bigoplus_k\sigma_k^*H$ (`SplitCover.shriekObjIso`), $\pi_*H\simeq\bigoplus_k\sigma_k^*H$ (`SplitCover.pushforwardObjIso`), hence $\pi_!H\simeq\pi_*H$ (`SplitCover.shriekIsoPushforwardObj`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_Etale_SplitCovers`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   SGA 4, Exp. XVII, 5.1; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_ea.hex_90.Def_FiniteFields_Etale_ConstructibleStalks
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_f8.hex_8f.Def_FiniteFields_Etale_Points
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_52.hex_70.Def_WeilConjectures_Etale_ShriekStrataFiniteLocallyConstant
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Theorems.hex_77.hex_74.Thm_WeilConjectures_Etale_SplitCover_isIso_of_restr
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward and extension by zero along a split cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open scoped ZeroObject

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Biproduct

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasFiniteBiproducts C] (G : C ⥤ D) [G.Additive] {n : ℕ} (f : Fin n → C)

end Biproduct

namespace SplitCover

variable {X Y : Scheme.{u}} {π : Y ⟶ X} (S : SplitCover π)

theorem isIso_shriekDecomp (H : SmallEtaleAbelianSheaf Y) :
    IsIso (biproduct.desc fun k ↦ (shriekAdj (S.σ k)).counit.app H) := by
  apply S.isIso_of_restr
  intro l
  refine isIso_map_biproduct_desc (restr (S.σ l)) _ _ l (fun k hk ↦ ?_) ?_
  · have := S.isEmpty_pullback k l hk
    exact (isZero_pullback_shriek (S.σ k) (S.σ l) _).of_iso ((restrIsoPullback (S.σ l)).app _)
  · have h := (shriekAdj (S.σ l)).right_triangle_components H
    rw [← (IsIso.inv_eq_of_hom_inv_id h)]
    infer_instance

theorem isIso_pushforwardDecomp (H : SmallEtaleAbelianSheaf Y) :
    IsIso (biproduct.lift fun k ↦ (restrAdj (S.σ k)).unit.app H) := by
  apply S.isIso_of_restr
  intro l
  refine isIso_map_biproduct_lift (restr (S.σ l)) _ _ l (fun k hk ↦ ?_) ?_
  · have := S.isEmpty_pullback l k (Ne.symm hk)
    exact isZero_restr_pushforward (S.σ l) (S.σ k) _
  · have h := (restrAdj (S.σ l)).left_triangle_components H
    rw [← IsIso.inv_eq_of_inv_hom_id h]
    infer_instance

end SplitCover

section Split

variable {X Y : Scheme.{u}}

variable {π : Y ⟶ X}

def SplitCover.shriekObjIso [Etale π] (S : SplitCover π) (H : SmallEtaleAbelianSheaf Y) :
    (shriek π).obj H ≅ ⨁ fun k ↦ (restr (S.σ k)).obj H :=
  (shriek π).mapIso (@asIso _ _ _ _ (biproduct.desc fun k ↦ (shriekAdj (S.σ k)).counit.app H)
      (S.isIso_shriekDecomp H)).symm ≪≫
    (shriek π).mapBiproduct _ ≪≫
    biproduct.mapIso (fun k ↦ ((shriekCompIso (S.σ k) π).app _).symm ≪≫
      (shriekIsoOfEqId _ (S.σ_π k)).app _)

def SplitCover.pushforwardObjIso (S : SplitCover π) (H : SmallEtaleAbelianSheaf Y) :
    (smallEtalePushforward π).obj H ≅ ⨁ fun k ↦ (restr (S.σ k)).obj H :=
  have : (smallEtalePushforward π).IsRightAdjoint :=
    (smallEtalePullbackPushforwardAdjunction π).isRightAdjoint
  (smallEtalePushforward π).mapIso
      (@asIso _ _ _ _ (biproduct.lift fun k ↦ (restrAdj (S.σ k)).unit.app H)
        (S.isIso_pushforwardDecomp H) ≪≫ biproduct.isoProduct _) ≪≫
    PreservesProduct.iso (smallEtalePushforward π) _ ≪≫
    Pi.mapIso (fun k ↦ (smallEtalePushforwardComp (S.σ k) π).app _ ≪≫
      (pushforwardIsoOfEqId _ (S.σ_π k)).app _) ≪≫
    (biproduct.isoProduct _).symm

def SplitCover.shriekIsoPushforwardObj [Etale π] (S : SplitCover π)
    (H : SmallEtaleAbelianSheaf Y) : (shriek π).obj H ≅ (smallEtalePushforward π).obj H :=
  S.shriekObjIso H ≪≫ (S.pushforwardObjIso H).symm

end Split

end WeilConjectures.Etale


