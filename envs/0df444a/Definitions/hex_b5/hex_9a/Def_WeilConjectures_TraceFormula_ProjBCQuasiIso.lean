-- Prove2me | Definitions.hex_b5.hex_9a.Def_WeilConjectures_TraceFormula_ProjBCQuasiIso
-- name    : WeilConjectures_TraceFormula_ProjBCQuasiIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:59.111234+00:00
-- url     : https://prove2.me/theorems/b59af28b-9723-5e9c-b362-5e24ee5a9d9e
-- title:
--   Base change maps of pushed-forward resolutions
-- statement:
--   - `eZero`: $p_*G\to H^0(p_*P)$ for an injective resolution $P$ of $G$.
--   - `mExt₁`, `mExt₂`: comparison of the complexes indexed by $\mathbb Z$ with the extension of those indexed by $\mathbb N$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e4.hex_e0.Def_WeilConjectures_TraceFormula_ProjBCHomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change maps of pushed-forward resolutions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Pi0

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [G.PreservesHomology]

end Pi0

section Zero

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

/-- The map `p_* G ⟶ H⁰(p_* P)` for an injective resolution `P` of `G`. -/
abbrev eZero {Z W : Scheme.{u}} (p : W ⟶ Z) {G : SmallEtaleAbelianSheaf W}
    (P : InjectiveResolution G) :
    (smallEtalePushforward p).obj G ⟶
      (((smallEtalePushforward p).mapHomologicalComplex _).obj P.cocomplex).homology 0 :=
  P.toRightDerivedZero' (smallEtalePushforward p) ≫
    (((smallEtalePushforward p).mapHomologicalComplex _).obj P.cocomplex).homologyπ 0

omit h R R' ψ in

lemma zeroIso_apply (f : Y ⟶ X) (V : (SmallEtaleSite X)ᵒᵖ)
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V.unop)) F 0) :
    ((higherDirectImageZeroIso f).hom.app F).hom.app V ((toHigherDirectImage f 0 F).app V x) =
      extFreeZeroEquiv _ _ F x := by
  have key : toSheafify (smallEtaleSiteTopology X) (relHPre f 0 F) ≫
      ((higherDirectImageZeroIso f).hom.app F).hom =
      (relHZeroIso (smallEtaleSiteTopology Y) (smallEtaleBaseChange f)).hom.app F ≫
        ((smallEtaleBaseChange f).sheafPushforwardContinuousCompSheafToPresheafIso Ab.{u + 1}
          (smallEtaleSiteTopology X) (smallEtaleSiteTopology Y)).inv.app F := by
    simp only [higherDirectImageZeroIso, Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, asIso_hom, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
      Category.id_comp, Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom]
    erw [← toSheafify_naturality_assoc, ← toSheafify_naturality_assoc,
      sheafificationAdjunction_counit_app_val, toSheafify_sheafifyLift_assoc]
    rfl
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app key V) x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at e
  erw [e]
  rfl

end Zero

section Int

lemma isIso_extendMapG_id {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (G : C ⥤ D) [G.Additive] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') (K : HomologicalComplex C c) :
    IsIso (extendMapG G e (𝟙 ((G.mapHomologicalComplex c).obj K))) := by
  suffices ∀ i', IsIso ((extendMapG G e (𝟙 ((G.mapHomologicalComplex c).obj K))).f i') from
    HomologicalComplex.Hom.isIso_of_components _
  intro i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi
    rw [extendMapG_f G e _ hi]
    infer_instance
  · have h1 : IsZero (G.obj ((K.extend e).X i')) :=
      G.map_isZero (K.isZero_extend_X e i' (fun j hj ↦ hi ⟨j, hj⟩))
    have h2 : IsZero ((((G.mapHomologicalComplex c).obj K).extend e).X i') :=
      HomologicalComplex.isZero_extend_X _ e i' (fun j hj ↦ hi ⟨j, hj⟩)
    exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

/-- The `ℤ`-indexed complex `g^* f_* R` as the extension of its `ℕ`-indexed version. -/
abbrev mExt₁ : (cxPull g).obj ((cxPush f).obj R.cochainComplex) ⟶
    (((smallEtalePullback g).mapHomologicalComplex _).obj
      (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex)).extend
        ComplexShape.embeddingUpNat :=
  extendMapG (smallEtalePushforward f ⋙ smallEtalePullback g) ComplexShape.embeddingUpNat (𝟙 _)

/-- The `ℤ`-indexed complex `f'_* R'` as the extension of its `ℕ`-indexed version. -/
abbrev mExt₂ : (cxPush f').obj R'.cochainComplex ⟶
    (((smallEtalePushforward f').mapHomologicalComplex _).obj R'.cocomplex).extend
      ComplexShape.embeddingUpNat :=
  extendMapG (smallEtalePushforward f') ComplexShape.embeddingUpNat (𝟙 _)

end Int

end WeilConjectures.TraceFormula.Proj


