-- Prove2me | Definitions.hex_fd.hex_9a.Def_WeilConjectures_Etale_CohPullbackIso
-- name    : WeilConjectures_Etale_CohPullbackIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:14:23.000158+00:00
-- url     : https://prove2.me/theorems/fd9a7afe-643f-59c3-a5a1-acf6140b401d
-- title:
--   Pullback along an isomorphism of schemes is bijective on étale Ext groups
-- statement:
--   Abstract part: in an abelian category with Ext groups, composing with isomorphisms on either side is bijective on $\operatorname{Ext}^n$ (`ext_precomp_bijective`, `ext_postcomp_bijective`, `ext_conj_bijective`); and for exact additive functors $F:\mathcal C\to\mathcal D$, $G:\mathcal D\to\mathcal C$ with $G\circ F\cong\mathrm{id}$ and $F\circ G\cong\mathrm{id}$ between abelian categories with enough injectives, the map induced by $F$ on $\operatorname{Ext}^n(X,Y)$ is bijective (`mapExactFunctor_bijective_of_iso`).
--
--   Étale part: for an isomorphism of schemes $a:A\to B$,
--   - `pullbackCompInvIso a` and `pullbackInvCompIso a` are the isomorphisms $(a^{-1})^{*}a^{*}\cong\mathrm{id}$ and $a^{*}(a^{-1})^{*}\cong\mathrm{id}$ of pullback functors on abelian étale sheaves;
--   - the pullback map `pbExt a q G W` on $\operatorname{Ext}^q(\mathbb Z[W],G)$ is bijective (`pbExt_bijective_of_isIso`).
-- source:
--   Auxiliary result of this formalization (bookkeeping of canonical isomorphisms), no specific source.  Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback along an isomorphism of schemes is bijective on étale Ext groups -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CohPb

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Abstract

universe w v u₁

variable {C : Type u₁} [Category.{v} C] [Abelian C] [HasExt.{w} C]

lemma ext_precomp_bijective {X' X Y : C} (e : X' ≅ X) (n : ℕ) :
    Function.Bijective (fun z : Ext X Y n ↦ (Ext.mk₀ e.hom).comp z (zero_add n)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun z ↦ (Ext.mk₀ e.inv).comp z (zero_add n), fun z ↦ ?_, fun z ↦ ?_⟩
  · simp only [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]
  · simp only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]

lemma ext_postcomp_bijective {X Y Y' : C} (e : Y ≅ Y') (n : ℕ) :
    Function.Bijective (fun z : Ext X Y n ↦ z.comp (Ext.mk₀ e.hom) (add_zero n)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun z ↦ z.comp (Ext.mk₀ e.inv) (add_zero n), fun z ↦ ?_, fun z ↦ ?_⟩
  · simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Ext.comp_mk₀_id]
  · simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
      Ext.comp_mk₀_id]

lemma ext_conj_bijective {X' X Y Y' : C} (e : X' ≅ X) (f : Y ≅ Y') (n : ℕ) :
    Function.Bijective (fun z : Ext X Y n ↦
      (Ext.mk₀ e.hom).comp (z.comp (Ext.mk₀ f.hom) (add_zero n)) (zero_add n)) :=
  (ext_precomp_bijective (Y := Y') e n).comp (ext_postcomp_bijective (X := X) f n)

lemma bijective_of_comp_eq_id {α β : Type*} {K : β → α} {φ : α → β}
    (hK : Function.Bijective K) (h : ∀ x, K (φ x) = x) : Function.Bijective φ := by
  refine ⟨fun x y hxy ↦ by rw [← h x, ← h y, hxy], fun y ↦ ⟨K y, hK.1 ?_⟩⟩
  rw [h]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma mapExactFunctor_comp_bijective [EnoughInjectives C] {D : Type*} [Category D] [Abelian D]
    [HasExt.{w} D] (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (η : F ⋙ G ≅ 𝟭 C) (X Y : C) (n : ℕ) :
    Function.Bijective (fun x : Ext X Y n ↦ (x.mapExactFunctor F).mapExactFunctor G) := by
  refine bijective_of_comp_eq_id (ext_conj_bijective (η.app X).symm (η.app Y) n) (fun x ↦ ?_)
  show (Ext.mk₀ (η.app X).symm.hom).comp (((x.mapExactFunctor F).mapExactFunctor G).comp
    (Ext.mk₀ (η.app Y).hom) (add_zero n)) (zero_add n) = x
  rw [← ExtMap.mapExactFunctor_comp_functor]
  exact mapExactFunctor_conj (F ⋙ G) η x

theorem mapExactFunctor_bijective_of_iso [EnoughInjectives C] {D : Type*} [Category D]
    [Abelian D] [HasExt.{w} D] [EnoughInjectives D] (F : C ⥤ D) (G : D ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (η : F ⋙ G ≅ 𝟭 C) (ε : G ⋙ F ≅ 𝟭 D) (X Y : C) (n : ℕ) :
    Function.Bijective (fun x : Ext X Y n ↦ x.mapExactFunctor F) := by
  have h1 := mapExactFunctor_comp_bijective F G η X Y n
  have h2 := (mapExactFunctor_comp_bijective G F ε (F.obj X) (F.obj Y) n).1
  refine ⟨fun x y hxy ↦ h1.1 (by simp only at hxy ⊢; rw [hxy]), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := h1.2 (y.mapExactFunctor G)
  refine ⟨x, ?_⟩
  have hinj : Function.Injective (fun z : Ext (F.obj X) (F.obj Y) n ↦ z.mapExactFunctor G) :=
    fun a b hab ↦ h2 (by simp only at hab ⊢; rw [hab])
  exact hinj hx

end Abstract

universe u

variable {A B : Scheme.{u}}

/-- For an isomorphism `a`, pulling back along `a` then along `inv a` is isomorphic to the identity. -/
def pullbackCompInvIso (a : A ⟶ B) [IsIso a] :
    smallEtalePullback a ⋙ smallEtalePullback (inv a) ≅ 𝟭 _ :=
  (smallEtalePullbackComp (inv a) a).symm ≪≫
    eqToIso (congrArg smallEtalePullback (IsIso.inv_hom_id a)) ≪≫ smallEtalePullbackId B

/-- For an isomorphism `a`, pulling back along `inv a` then along `a` is isomorphic to the identity. -/
def pullbackInvCompIso (a : A ⟶ B) [IsIso a] :
    smallEtalePullback (inv a) ⋙ smallEtalePullback a ≅ 𝟭 _ :=
  (smallEtalePullbackComp a (inv a)).symm ≪≫
    eqToIso (congrArg smallEtalePullback (IsIso.hom_inv_id a)) ≪≫ smallEtalePullbackId A

theorem pbExt_bijective_of_isIso (a : A ⟶ B) [IsIso a] (q : ℕ) (G : SmallEtaleAbelianSheaf B)
    (W : B.Etale) : Function.Bijective (pbExt a q G W) :=
  (ext_precomp_bijective (pullbackFreeIso a W).symm q).comp
    (mapExactFunctor_bijective_of_iso (smallEtalePullback a) (smallEtalePullback (inv a))
      (pullbackCompInvIso a) (pullbackInvCompIso a) _ G q)

end WeilConjectures.Etale.CohPb


