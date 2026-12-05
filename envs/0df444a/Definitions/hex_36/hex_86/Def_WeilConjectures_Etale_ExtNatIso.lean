-- Prove2me | Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
-- name    : WeilConjectures_Etale_ExtNatIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:23.837743+00:00
-- url     : https://prove2.me/theorems/368600d9-ead4-40f8-a5d2-990644f9894a
-- title:
--   Exact functors on Ext groups: natural isomorphisms
-- statement:
--   Let $C$, $D$, $E$ be abelian categories (in the same universes) with $\operatorname{Ext}$ groups, $C$ having enough injectives.
--
--   - If $F\colon C\to C$ is exact and $\tau\colon F\cong\mathrm{id}$, then for every $e\in\operatorname{Ext}^n(X,Y)$: $\tau_X^{-1}\circ F(e)\circ\tau_Y=e$.
--   - If $F,G\colon C\to D$ are exact and $\sigma\colon F\cong G$, then $\sigma_X^{-1}\circ F(e)\circ\sigma_Y=G(e)$.
--   - For exact $F\colon C\to D$ and $H\colon D\to E$: $(H\circ F)(e)=H(F(e))$.
--
--   Composition is written in the order of Mathlib's `Ext.comp`.
-- source:
--   Standard homological algebra; no single published statement was used. `Ext.mapExactFunctor`: Mathlib. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exact functors on Ext groups: natural isomorphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.Etale

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (τ : F ≅ 𝟭 C)

/-- The morphism of short complexes from `F(S)` to `S` given by a natural isomorphism from `F` to the identity. -/
@[simps]
def shortComplexMapIso (S : ShortComplex C) : S.map F ⟶ S where
  τ₁ := τ.hom.app S.X₁
  τ₂ := τ.hom.app S.X₂
  τ₃ := τ.hom.app S.X₃
  comm₁₂ := (τ.hom.naturality S.f).symm
  comm₂₃ := (τ.hom.naturality S.g).symm

theorem mapExactFunctor_conj {X Y : C} {n : ℕ} (e : Ext.{w} X Y n) :
    (Ext.mk₀ (τ.inv.app X)).comp ((e.mapExactFunctor F).comp (Ext.mk₀ (τ.hom.app Y))
      (add_zero n)) (zero_add n) = e := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 1
    have := τ.hom.naturality f
    simp only [Functor.id_map] at this
    rw [this, Iso.inv_hom_id_app_assoc]
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ X hS e (Ext.eq_zero_of_injective _) rfl
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    have hnat := (hS.map_of_exact F).extClass_naturality hS (shortComplexMapIso F τ S)
    simp only [shortComplexMapIso_τ₁, shortComplexMapIso_τ₃] at hnat
    have key : ∀ (E' : Ext.{w} (F.obj (cokernel (Injective.ι Y))) (F.obj Y) 1),
        E'.comp (Ext.mk₀ (τ.hom.app Y)) (add_zero 1) =
          (Ext.mk₀ (τ.hom.app _)).comp hS.extClass (zero_add 1) →
        (Ext.mk₀ (τ.inv.app X)).comp (((Ext.mapExactFunctor F y).comp E' rfl).comp
          (Ext.mk₀ (τ.hom.app Y)) (add_zero _)) (zero_add _) = y.comp hS.extClass rfl := by
      intro E' h
      rw [Ext.comp_assoc_of_third_deg_zero, h,
        ← Ext.comp_assoc (a₁ := n) (a₂ := 0) (a₃ := 1) _ _ _ (add_zero n) (zero_add 1) (by lia),
        ← Ext.comp_assoc (a₁ := 0) (a₂ := n) (a₃ := 1) _ _ _ (zero_add n) rfl (by lia), ih]
    exact key _ hnat

section General

variable {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D] {E : Type u} [Category.{v} E]
  [Abelian E] [HasExt.{w} E]
  (F G : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (σ : F ≅ G)

/-- The morphism of short complexes from `F(S)` to `G(S)` given by a natural isomorphism from `F` to `G`. -/
@[simps]
def shortComplexMapNat (S : ShortComplex C) : S.map F ⟶ S.map G where
  τ₁ := σ.hom.app S.X₁
  τ₂ := σ.hom.app S.X₂
  τ₃ := σ.hom.app S.X₃
  comm₁₂ := (σ.hom.naturality S.f).symm
  comm₂₃ := (σ.hom.naturality S.g).symm

theorem mapExactFunctor_natIso {X Y : C} {n : ℕ} (e : Ext.{w} X Y n) :
    (Ext.mk₀ (σ.inv.app X)).comp ((e.mapExactFunctor F).comp (Ext.mk₀ (σ.hom.app Y))
      (add_zero n)) (zero_add n) = e.mapExactFunctor G := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 1
    rw [σ.hom.naturality f, Iso.inv_hom_id_app_assoc]
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ X hS e (Ext.eq_zero_of_injective _) rfl
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass]
    have hnat := (hS.map_of_exact F).extClass_naturality (hS.map_of_exact G)
      (shortComplexMapNat F G σ S)
    simp only [shortComplexMapNat_τ₁, shortComplexMapNat_τ₃] at hnat
    have key : ∀ (E₁ : Ext.{w} (F.obj (cokernel (Injective.ι Y))) (F.obj Y) 1)
        (E₂ : Ext.{w} (G.obj (cokernel (Injective.ι Y))) (G.obj Y) 1),
        E₁.comp (Ext.mk₀ (σ.hom.app Y)) (add_zero 1) =
          (Ext.mk₀ (σ.hom.app _)).comp E₂ (zero_add 1) →
        (Ext.mk₀ (σ.inv.app X)).comp (((Ext.mapExactFunctor F y).comp E₁ rfl).comp
          (Ext.mk₀ (σ.hom.app Y)) (add_zero _)) (zero_add _) =
          (Ext.mapExactFunctor G y).comp E₂ rfl := by
      intro E₁ E₂ h
      rw [Ext.comp_assoc_of_third_deg_zero, h,
        ← Ext.comp_assoc (a₁ := n) (a₂ := 0) (a₃ := 1) _ _ _ (add_zero n) (zero_add 1) (by lia),
        ← Ext.comp_assoc (a₁ := 0) (a₂ := n) (a₃ := 1) _ _ _ (zero_add n) rfl (by lia), ih]
    exact key _ _ hnat

variable (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

theorem mapExactFunctor_functor_comp {X Y : C} {n : ℕ} (e : Ext.{w} X Y n) :
    e.mapExactFunctor (F ⋙ H) = (e.mapExactFunctor F).mapExactFunctor H := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ X hS e (Ext.eq_zero_of_injective _) rfl
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, ih]
    congr 1
    rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
    exact (Ext.mapExactFunctor_extClass H (hS.map_of_exact F)).symm

end General

end WeilConjectures.Etale


