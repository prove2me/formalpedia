-- Prove2me | Definitions.hex_71.hex_d4.Def_WeilConjectures_HigherDirectImage_CurveResBC
-- name    : WeilConjectures_HigherDirectImage_CurveResBC
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:40:12.99939+00:00
-- url     : https://prove2.me/theorems/71d400c3-28a7-50a2-9b4a-627cd02a0440
-- title:
--   Restriction and finite base change
-- statement:
--   For a cartesian square $Y'\to Y$, $Y'\to X'$, $f:Y\to X$, $g:X'\to X$, the file proves the Beck–Chevalley compatibility of the counits ($g'^*\varepsilon_f$ versus $f'^*(\mathrm{bc})\circ\varepsilon_{f'}$) and auxiliary compatibilities of pushforward and pullback composites.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959), p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange
import Definitions.hex_a8.hex_15.Def_WeilConjectures_HigherDirectImage_CurveResFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction and finite base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale WeilConjectures.Etale.CohPb WeilConjectures.Etale.GabberAffine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

local notation "adj" => smallEtalePullbackPushforwardAdjunction

lemma bc2_hom_ext {T Y X : Scheme.{u}} (c : T ⟶ Y) (f : Y ⟶ X) (V : X.Etale) {W : T.Etale}
    (u v : W ⟶ (smallEtaleBaseChange c).obj ((smallEtaleBaseChange f).obj V))
    (huv : u.left ≫ pullback.fst _ c ≫ pullback.fst V.hom f =
      v.left ≫ pullback.fst _ c ≫ pullback.fst V.hom f) : u = v := by
  have hu : u.left ≫ pullback.snd _ c = W.hom := MorphismProperty.Over.w u
  have hv : v.left ≫ pullback.snd _ c = W.hom := MorphismProperty.Over.w v
  have key : ∀ w : W ⟶ (smallEtaleBaseChange c).obj ((smallEtaleBaseChange f).obj V),
      w.left ≫ pullback.snd _ c = W.hom →
        w.left ≫ pullback.fst _ c ≫ pullback.snd V.hom f = W.hom ≫ c := by
    intro w hw
    have := pullback.condition (f := ((smallEtaleBaseChange f).obj V).hom) (g := c)
    change w.left ≫ pullback.fst _ c ≫ pullback.snd V.hom f = W.hom ≫ c
    rw [show pullback.fst _ c ≫ pullback.snd V.hom f = pullback.snd _ c ≫ c from this,
      ← Category.assoc, hw]
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [Category.assoc] using huv
    · rw [Category.assoc, Category.assoc, key u hu, key v hv]
  · rw [hu, hv]

@[reassoc]
lemma bcComp_hom_left_fst {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (W : C.Etale) :
    ((bcComp a b).hom.app W).left ≫ pullback.fst ((smallEtaleBaseChange b).obj W).hom a ≫
      pullback.fst W.hom b = pullback.fst W.hom (a ≫ b) := by
  rw [← ShStalk.bcComp_inv_left_fst, ← Category.assoc, ← MorphismProperty.Comma.comp_left]
  erw [Iso.hom_inv_id_app]
  exact Category.id_comp _

lemma pushforwardComp_hom_app {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (H : SmallEtaleAbelianSheaf A) (V : C.Etale) :
    ((smallEtalePushforwardComp a b).hom.app H).hom.app (op V) =
      H.obj.map ((bcComp a b).hom.app V).op := by
  simp [smallEtalePushforwardComp, Functor.sheafPushforwardContinuousComp',
    Functor.sheafPushforwardContinuousComp]
  rfl

lemma pushforward_eqToHom_app {A B : Scheme.{u}} {c c' : A ⟶ B} (h : c = c')
    (H : SmallEtaleAbelianSheaf A) (V : B.Etale) :
    (eqToHom (congrArg (fun c ↦ (smallEtalePushforward c).obj H) h)).hom.app (op V) =
      H.obj.map (eqToHom (congrArg (fun c ↦ (smallEtaleBaseChange c).obj V) h.symm)).op := by
  subst h
  simp
  rfl

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

lemma theta_pushforwardComp (H : SmallEtaleAbelianSheaf Y') :
    (bcTheta h).app H ≫ (smallEtalePushforwardComp f' g).hom.app H =
      (smallEtalePushforwardComp g' f).hom.app H ≫
        eqToHom (congrArg (fun c ↦ (smallEtalePushforward c).obj H) h.w) := by
  ext ⟨V⟩ : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [bcTheta_app, pushforwardComp_hom_app, pushforwardComp_hom_app, pushforward_eqToHom_app,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  congr 2
  · apply bc2_hom_ext
    rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, Category.assoc,
      Category.assoc, bcComp_hom_left_fst, ShStalk.eqToHom_bc_left_fst h.w.symm]
    change _ ≫ bcTauLeft h V.hom ≫ pullback.fst (pullback.snd V.hom f) g' ≫
      pullback.fst V.hom f = _
    rw [bcTauLeft_fst_fst]
    exact bcComp_hom_left_fst f' g V
  · exact h.w

@[reassoc]
lemma unit_pullbackComp {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (M : SmallEtaleAbelianSheaf C) (N : SmallEtaleAbelianSheaf A)
    (ψ : (smallEtalePullback a).obj ((smallEtalePullback b).obj M) ⟶ N) :
    (adj (a ≫ b)).unit.app M ≫
        (smallEtalePushforward (a ≫ b)).map ((smallEtalePullbackComp a b).hom.app M ≫ ψ) =
      (adj b).unit.app M ≫ (smallEtalePushforward b).map ((adj a).unit.app _ ≫
        (smallEtalePushforward a).map ψ) ≫ (smallEtalePushforwardComp a b).hom.app N := by
  have key := unit_conjugateEquiv_symm (adj (a ≫ b)) ((adj b).comp (adj a))
    (smallEtalePushforwardComp a b).inv M
  have hβ : (conjugateEquiv (adj (a ≫ b)) ((adj b).comp (adj a))).symm
      (smallEtalePushforwardComp a b).inv = (smallEtalePullbackComp a b).inv := rfl
  rw [hβ, Adjunction.comp_unit_app] at key
  have e : (adj (a ≫ b)).unit.app M = ((adj b).unit.app M ≫
      (smallEtalePushforward b).map ((adj a).unit.app _)) ≫
        (smallEtalePushforward a ⋙ smallEtalePushforward b).map
          ((smallEtalePullbackComp a b).inv.app M) ≫
        (smallEtalePushforwardComp a b).hom.app _ := by
    rw [← Category.assoc, ← key, Category.assoc, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  rw [e]
  simp only [Category.assoc]
  rw [(smallEtalePushforwardComp a b).hom.naturality_assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app_assoc, ← (smallEtalePushforwardComp a b).hom.naturality ψ,
    Functor.comp_map, Functor.map_comp, Category.assoc]

lemma unit_eqToHom {A B : Scheme.{u}} {c c' : A ⟶ B} (hc : c = c')
    (M : SmallEtaleAbelianSheaf B) (N : SmallEtaleAbelianSheaf A)
    (φ : (smallEtalePullback c').obj M ⟶ N) :
    (adj c).unit.app M ≫ (smallEtalePushforward c).map
        (eqToHom (congrArg (fun c ↦ (smallEtalePullback c).obj M) hc) ≫ φ) =
      (adj c').unit.app M ≫ (smallEtalePushforward c').map φ ≫
        eqToHom (congrArg (fun c ↦ (smallEtalePushforward c).obj N) hc.symm) := by
  subst hc
  simp

theorem bc_counit (G : SmallEtaleAbelianSheaf Y) :
    eqToHom (congrArg (fun c ↦ (smallEtalePullback c).obj ((smallEtalePushforward f).obj G))
        h.w.symm) ≫ (smallEtalePullbackComp g' f).hom.app _ ≫
        (smallEtalePullback g').map ((adj f).counit.app G :
          (smallEtalePullback f).obj ((smallEtalePushforward f).obj G) ⟶ G) =
      (smallEtalePullbackComp f' g).hom.app _ ≫ (smallEtalePullback f').map ((bcMap h).app G) ≫
        ((adj f').counit.app _ : (smallEtalePullback f').obj ((smallEtalePushforward f').obj
          ((smallEtalePullback g').obj G)) ⟶ (smallEtalePullback g').obj G) := by
  apply ((adj (f' ≫ g)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, unit_eqToHom h.w.symm]
  have e1 := unit_pullbackComp g' f ((smallEtalePushforward f).obj G)
    ((smallEtalePullback g').obj G) ((smallEtalePullback g').map ((adj f).counit.app G))
  rw [← Category.assoc ((adj (g' ≫ f)).unit.app _)]
  rw [e1, unit_pullbackComp, Adjunction.unit_naturality,
    Functor.map_comp (smallEtalePushforward f'), Adjunction.unit_naturality_assoc]
  simp only [Functor.comp_obj, Functor.id_obj]
  rw [Adjunction.right_triangle_components, Category.comp_id]
  simp only [Category.assoc]
  rw [Functor.map_comp (smallEtalePushforward f), Category.assoc,
    Adjunction.right_triangle_components_assoc,
    ← reassoc_of% (bcMap_transpose h G), theta_pushforwardComp]

end WeilConjectures.HigherDirectImage.Res


