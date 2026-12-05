-- Prove2me | Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
-- name    : WeilConjectures_Etale_LowerShriek
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:37:29.971077+00:00
-- url     : https://prove2.me/theorems/0ca3694b-e901-4a39-a5e7-12bcb534db8a
-- title:
--   Extension by zero along an étale morphism
-- statement:
--   Let $j\colon U\to X$ be an étale morphism of schemes.
--
--   - $j_\sharp\colon U_{\mathrm{et}}\to X_{\mathrm{et}}$ sends $W\to U$ to the composite $W\to U\to X$. It is left adjoint to base change along $j$ and it is a continuous functor between the small étale sites.
--   - The **restriction** $j^*\colon\mathrm{Ab}(X_{\mathrm{et}})\to\mathrm{Ab}(U_{\mathrm{et}})$ is precomposition with $j_\sharp$. It is left adjoint to $j_*$, hence canonically isomorphic to the inverse image functor.
--   - The **extension by zero** $j_!\colon\mathrm{Ab}(U_{\mathrm{et}})\to\mathrm{Ab}(X_{\mathrm{et}})$ is the left adjoint of $j^*$.
--
--   The bundle provides the adjoint triple $j_!\dashv j^*\dashv j_*$ on abelian sheaves with values in the universe above that of the schemes.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 70, Definition 70.1 (tag 03S3), p. 113–114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an étale morphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

/-- The functor `j_♯` from the small étale site of `U` to that of `X`, composition with the étale morphism `j`. -/
def etaleMap : SmallEtaleSite U ⥤ SmallEtaleSite X :=
  MorphismProperty.Over.map ⊤ (P := @Etale) (f := j) inferInstance

@[simp]
lemma etaleMap_obj_left (W : SmallEtaleSite U) : ((etaleMap j).obj W).left = W.left := rfl

@[simp]
lemma etaleMap_obj_hom (W : SmallEtaleSite U) : ((etaleMap j).obj W).hom = W.hom ≫ j := rfl

@[simp]
lemma etaleMap_map_left {W W' : SmallEtaleSite U} (g : W ⟶ W') :
    ((etaleMap j).map g).left = g.left := rfl

/-- The functor `j_♯` is left adjoint to base change along `j`. -/
def etaleMapAdj : etaleMap j ⊣ smallEtaleBaseChange j :=
  MorphismProperty.Over.mapPullbackAdj @Etale ⊤ j inferInstance trivial

omit [Etale j] in
lemma map_op_apply_of_eq {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Type*) {A B D : C}
    (f : A ⟶ D) (a : A ⟶ B) (b : B ⟶ D) (h : f = a ≫ b) (y : P.obj (Opposite.op D)) :
    P.map f.op y = P.map a.op (P.map b.op y) := by
  subst h; simp

lemma etaleMap_coverPreserving :
    CoverPreserving (smallEtaleSiteTopology U) (smallEtaleSiteTopology X) (etaleMap j) where
  cover_preserve {W} S hS := by
    have hS' := (Functor.mem_restrictedTopology_iff
      (G := MorphismProperty.Over.forget @Etale ⊤ U)
      (K := Scheme.overGrothendieckTopology @Etale U)).mp hS
    refine (Functor.mem_restrictedTopology_iff
      (G := MorphismProperty.Over.forget @Etale ⊤ X)
      (K := Scheme.overGrothendieckTopology @Etale X)).mpr ?_
    have e : (S.functorPushforward (etaleMap j)).functorPushforward
        (MorphismProperty.Over.forget @Etale ⊤ X) =
        (S.functorPushforward (MorphismProperty.Over.forget @Etale ⊤ U)).functorPushforward
          (CategoryTheory.Over.map j) :=
      (Sieve.functorPushforward_comp (etaleMap j) (MorphismProperty.Over.forget @Etale ⊤ X)
        S).symm.trans
        (Sieve.functorPushforward_comp (MorphismProperty.Over.forget @Etale ⊤ U)
          (CategoryTheory.Over.map j) S)
    refine e ▸ ?_
    exact (GrothendieckTopology.over_map_coverPreserving Scheme.etaleTopology j).cover_preserve hS'

lemma etaleMap_compatiblePreserving :
    CompatiblePreserving (smallEtaleSiteTopology X) (etaleMap j) where
  compatible {F Z _ x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h} := by
    have hW : f₁.left ≫ Y₁.hom ≫ j = W.hom := by simpa using f₁.w
    have : Etale (f₁.left ≫ Y₁.hom) := by
      have : Etale ((f₁.left ≫ Y₁.hom) ≫ j) := by
        rw [Category.assoc, hW]; exact W.prop
      exact Etale.of_comp _ j
    let W' : SmallEtaleSite U := MorphismProperty.Over.mk ⊤ (f₁.left ≫ Y₁.hom) this
    have h' : f₁.left ≫ g₁.left = f₂.left ≫ g₂.left := by
      exact congrArg (fun (k : W ⟶ (etaleMap j).obj Z) ↦ k.left) h
    let g₁' : W' ⟶ Y₁ := MorphismProperty.Over.homMk f₁.left rfl trivial
    let g₂' : W' ⟶ Y₂ := MorphismProperty.Over.homMk f₂.left (by
      change f₂.left ≫ Y₂.hom = f₁.left ≫ Y₁.hom
      have e₁ : g₁.left ≫ Z.hom = Y₁.hom := MorphismProperty.Over.w g₁
      have e₂ : g₂.left ≫ Z.hom = Y₂.hom := MorphismProperty.Over.w g₂
      rw [← e₁, ← e₂]
      have := congrArg (fun k ↦ k ≫ Z.hom) h'
      simp only [Category.assoc] at this
      exact this.symm) trivial
    let e : (etaleMap j).obj W' ≅ W :=
      MorphismProperty.Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ W.hom = (f₁.left ≫ Y₁.hom) ≫ j
        simpa using hW.symm)
    have key := congr_arg (F.obj.map e.inv.op)
      (hx g₁' g₂' hg₁ hg₂ (MorphismProperty.Over.Hom.ext h'))
    convert key using 1
    · exact map_op_apply_of_eq _ _ _ _ (MorphismProperty.Over.Hom.ext (by simp [e, g₁']; exact (Category.id_comp _).symm)) _
    · exact map_op_apply_of_eq _ _ _ _ (MorphismProperty.Over.Hom.ext (by simp [e, g₂']; exact (Category.id_comp _).symm)) _

instance etaleMap_isContinuous :
    (etaleMap j).IsContinuous (smallEtaleSiteTopology U) (smallEtaleSiteTopology X) :=
  Functor.isContinuous_of_coverPreserving (etaleMap_compatiblePreserving j)
    (etaleMap_coverPreserving j)

/-- Restriction `j^*` of abelian étale sheaves along an étale morphism `j`, defined as precomposition with `j_♯`. -/
def restr : SmallEtaleAbelianSheaf X ⥤ SmallEtaleAbelianSheaf U :=
  (etaleMap j).sheafPushforwardContinuous Ab.{u + 1}
    (smallEtaleSiteTopology U) (smallEtaleSiteTopology X)

@[simp]
lemma restr_obj_obj (F : SmallEtaleAbelianSheaf X) (W : (SmallEtaleSite U)ᵒᵖ) :
    ((restr j).obj F).obj.obj W = F.obj.obj (Opposite.op ((etaleMap j).obj W.unop)) := rfl

/-- The adjunction `j^* ⊣ j_*` for an étale morphism `j`. -/
def restrAdj : restr j ⊣ smallEtalePushforward j :=
  (etaleMapAdj j).sheafPushforwardContinuous (E := Ab.{u + 1})
    (smallEtaleSiteTopology U) (smallEtaleSiteTopology X)

/-- For an étale morphism `j`, restriction along `j` is naturally isomorphic to the inverse image functor. -/
def restrIsoPullback : restr j ≅ smallEtalePullback j :=
  (restrAdj j).leftAdjointUniq (smallEtalePullbackPushforwardAdjunction j)

/-- Extension by zero `j_!` of abelian étale sheaves along an étale morphism `j`, the left adjoint of restriction. -/
def shriek : SmallEtaleAbelianSheaf U ⥤ SmallEtaleAbelianSheaf X :=
  (etaleMap j).sheafPullback Ab.{u + 1} (smallEtaleSiteTopology U) (smallEtaleSiteTopology X)

/-- The adjunction `j_! ⊣ j^*` for an étale morphism `j`. -/
def shriekAdj : shriek j ⊣ restr j :=
  (etaleMap j).sheafAdjunctionContinuous Ab.{u + 1}
    (smallEtaleSiteTopology U) (smallEtaleSiteTopology X)

/-- The adjoint triple `j_! ⊣ j^* ⊣ j_*` for an étale morphism `j`. -/
def shriekTriple : Adjunction.Triple (shriek j) (restr j) (smallEtalePushforward j) :=
  ⟨shriekAdj j, restrAdj j⟩

instance restr_isLeftAdjoint : (restr j).IsLeftAdjoint := (restrAdj j).isLeftAdjoint
instance restr_isRightAdjoint : (restr j).IsRightAdjoint := (shriekAdj j).isRightAdjoint
instance shriek_isLeftAdjoint : (shriek j).IsLeftAdjoint := (shriekAdj j).isLeftAdjoint

end WeilConjectures.Etale


