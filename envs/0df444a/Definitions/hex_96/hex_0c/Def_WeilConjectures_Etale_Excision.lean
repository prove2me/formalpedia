-- Prove2me | Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
-- name    : WeilConjectures_Etale_Excision
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:50:22.103803+00:00
-- url     : https://prove2.me/theorems/960c539a-5429-5de1-a6af-d72123eed5a2
-- title:
--   The excision sequence of a closed immersion
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion of schemes, $U=X\setminus i(Z)$ the open complement and $j\colon U\to X$ its inclusion.
--
--   - Every point of $X$ lies in $U$ or in $i(Z)$, and $U\times_XZ$ is empty.
--   - $i_*\colon\mathrm{Ab}(Z_{\mathrm{et}})\to\mathrm{Ab}(X_{\mathrm{et}})$ preserves epimorphisms; it is additive and exact.
--   - For an abelian étale sheaf $F$ on $X$, the **excision complex** is $j_!j^*F\to F\to i_*i^*F$, formed by the counit of $j_!\dashv j^*$ and the unit of $i^*\dashv i_*$; the composite is zero.
--   - The restriction $j^*$ sends the counit $j_!j^*F\to F$ to an isomorphism, and $i^*$ sends the unit $F\to i_*i^*F$ to an isomorphism.
--
--   The bundle contains these definitions and statements with their proofs. The short exactness of the excision complex is a separate statement, not part of this bundle.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L), p. 116, and Proposition 46.4 (tag 04CA), p. 69. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_b8.hex_0d.Def_WeilConjectures_Etale_ClosedLiftEq
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_1e.hex_cd.Def_WeilConjectures_Etale_CounitFiber
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The excision sequence of a closed immersion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The open subscheme of `X` complementary to the image of a closed immersion. -/
def openCompl : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The open immersion of the complement of a closed immersion. -/
abbrev jCompl : (openCompl i).toScheme ⟶ X := (openCompl i).ι

instance isEmpty_pullback_jCompl : IsEmpty ↑(pullback (jCompl i) i) := by
  refine ⟨fun p ↦ ?_⟩
  have h₁ : (jCompl i) (pullback.fst (jCompl i) i p) ∈ (Set.range i)ᶜ := by
    exact (Scheme.Opens.range_ι (openCompl i)).subset ⟨_, rfl⟩
  apply h₁
  refine ⟨pullback.snd (jCompl i) i p, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]

lemma openCompl_cover (x : X) : x ∈ Set.range (jCompl i) ∨ x ∈ Set.range i := by
  by_cases h : x ∈ Set.range i
  · exact .inr h
  · left
    rw [Scheme.Opens.range_ι]
    exact h

lemma epi_map_iff_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (e : F ≅ G)
    {A B : C} (f : A ⟶ B) : Epi (F.map f) ↔ Epi (G.map f) := by
  constructor <;> intro h
  · rw [← NatIso.naturality_1 e f]; infer_instance
  · rw [← NatIso.naturality_2 e f]; infer_instance

/-- The direct image along a closed immersion preserves epimorphisms of abelian étale sheaves. -/
instance pushforward_preservesEpimorphisms_closed :
    (smallEtalePushforward i).PreservesEpimorphisms := by
  constructor
  intro F G φ hφ
  have key : ∀ Φ : (ocPoints (jCompl i) i).FullSubcategory,
      Epi (Φ.obj.sheafFiber (A := Ab.{u + 1}).map ((smallEtalePushforward i).map φ)) := by
    rintro ⟨_, ⟨t⟩⟩
    cases t with
    | inl t =>
      change Epi ((Point.ulift.{u, u + 1}
        (Scheme.pointSmallEtale (ocPt (jCompl i) i (.inl t)))).sheafFiber.map
          ((smallEtalePushforward i).map φ))
      rw [epi_map_iff_of_iso (sheafFiberOpenIso (jCompl i) i t)]
      have hz : IsZero ((sf (Scheme.pointSmallEtale (geomPt _ t))).obj
          ((restr (jCompl i)).obj ((smallEtalePushforward i).obj G))) :=
        Functor.map_isZero _ (isZero_restr_pushforward (jCompl i) i G)
      exact hz.epi _
    | inr t =>
      change Epi ((Point.ulift.{u, u + 1}
        (Scheme.pointSmallEtale (ocPt (jCompl i) i (.inr t)))).sheafFiber.map
          ((smallEtalePushforward i).map φ))
      rw [epi_map_iff_of_iso (sheafFiberClosedIso (jCompl i) i t)]
      change Epi ((sf _).map ((smallEtalePullback i).map ((smallEtalePushforward i).map φ)))
      have e : (smallEtalePullback i).map ((smallEtalePushforward i).map φ) =
          (smallEtalePullbackPushforwardAdjunction i).counit.app F ≫ φ ≫
            inv ((smallEtalePullbackPushforwardAdjunction i).counit.app G) := by
        have h := (smallEtalePullbackPushforwardAdjunction i).counit.naturality φ
        simp only [Functor.comp_map, Functor.id_map] at h
        rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [e, Functor.map_comp, Functor.map_comp]
      have : (sf (Scheme.pointSmallEtale (geomPt Z t))).PreservesEpimorphisms := inferInstance
      have : Epi ((sf (Scheme.pointSmallEtale (geomPt Z t))).map φ) := inferInstance
      infer_instance
  exact ((isConservative_openClosed (jCompl i) i (openCompl_cover i)).jointlyReflectEpimorphisms
    Ab.{u + 1}).epi _

instance pushforward_isRightAdjoint_closed : (smallEtalePushforward i).IsRightAdjoint :=
  (smallEtalePullbackPushforwardAdjunction i).isRightAdjoint

instance pushforward_additive_closed : (smallEtalePushforward i).Additive :=
  leftExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [leftExactFunctor_iff]
    infer_instance)

/-- The direct image along a closed immersion is an exact functor on abelian étale sheaves. -/
instance pushforward_preservesHomology_closed : (smallEtalePushforward i).PreservesHomology := by
  have : PreservesFiniteLimits (smallEtalePushforward i) := inferInstance
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

instance pushforward_preservesFiniteColimits_closed :
    PreservesFiniteColimits (smallEtalePushforward i) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The excision complex `j_! j^* F ⟶ F ⟶ i_* i^* F` of an abelian étale sheaf `F`, for a closed immersion `i` with open complement `j`. -/
@[simps]
def excisionComplex (F : SmallEtaleAbelianSheaf X) : ShortComplex (SmallEtaleAbelianSheaf X) :=
  ShortComplex.mk ((shriekAdj (jCompl i)).counit.app F)
    ((smallEtalePullbackPushforwardAdjunction i).unit.app F) (by
      apply ((shriekAdj (jCompl i)).homEquiv _ _).injective
      exact (isZero_restr_pushforward (jCompl i) i _).eq_of_tgt _ _)

lemma isIso_restr_counit (F : SmallEtaleAbelianSheaf X) :
    IsIso ((restr (jCompl i)).map ((shriekAdj (jCompl i)).counit.app F)) := by
  have h := (shriekAdj (jCompl i)).right_triangle_components F
  have e : (restr (jCompl i)).map ((shriekAdj (jCompl i)).counit.app F) =
      inv ((shriekAdj (jCompl i)).unit.app ((restr (jCompl i)).obj F)) :=
    IsIso.eq_inv_of_hom_inv_id h
  rw [e]; infer_instance

lemma isIso_pullback_unit (F : SmallEtaleAbelianSheaf X) :
    IsIso ((smallEtalePullback i).map ((smallEtalePullbackPushforwardAdjunction i).unit.app F)) := by
  have h := (smallEtalePullbackPushforwardAdjunction i).left_triangle_components F
  have e : (smallEtalePullback i).map ((smallEtalePullbackPushforwardAdjunction i).unit.app F) =
      inv ((smallEtalePullbackPushforwardAdjunction i).counit.app ((smallEtalePullback i).obj F)) :=
    IsIso.eq_inv_of_inv_hom_id h
  rw [e]; infer_instance

end WeilConjectures.Etale


