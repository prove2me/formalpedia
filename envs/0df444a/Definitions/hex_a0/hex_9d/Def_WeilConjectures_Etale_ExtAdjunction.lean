-- Prove2me | Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
-- name    : WeilConjectures_Etale_ExtAdjunction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:27.485407+00:00
-- url     : https://prove2.me/theorems/a09d9cbd-95f4-40f0-8d03-770343007f5a
-- title:
--   Ext groups and an adjunction of exact functors
-- statement:
--   Let $L\dashv R$ be an adjunction between abelian categories $C$ and $D$, with $L$ exact, and assume both categories have $\operatorname{Ext}$ groups.
--
--   - For $A$ in $C$, $B$ in $D$ and $n\ge0$ there is an additive map $\operatorname{Ext}^n_C(A,RB)\to\operatorname{Ext}^n_D(LA,B)$, $x\mapsto L(x)\circ\varepsilon_B$, where $\varepsilon$ is the counit.
--   - In degree $0$ it is bijective (it is the adjunction).
--   - $R$ preserves injective objects, because its left adjoint $L$ is exact.
--   - If $R$ is also exact and $D$ has enough injectives, the map is bijective for every $n$.
--
--   The proof of the last statement is by dimension shifting along an injective resolution in $D$.
-- source:
--   Standard homological algebra; no single published statement was used. `Ext` groups and `Ext.mapExactFunctor`: Mathlib (`Mathlib/Algebra/Homology/DerivedCategory/Ext`). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext groups and an adjunction of exact functors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [HasExt.{w} C] [HasExt.{w'} D]

open Abelian

/-- The additive map `Ext^n(A, R B) → Ext^n(L A, B)` sending `x` to the image of `x` under the exact functor `L` composed with the counit at `B`. -/
def extAdj (A : C) (B : D) (n : ℕ) : Ext.{w} A (R.obj B) n →+ Ext.{w'} (L.obj A) B n where
  toFun x := (x.mapExactFunctor L).comp (Ext.mk₀ (adj.counit.app B)) (add_zero n)
  map_zero' := by simp [Ext.mapExactFunctor_zero]
  map_add' a b := by simp [Ext.mapExactFunctor_add, Ext.add_comp]

lemma extAdj_apply {A : C} {B : D} {n : ℕ} (x : Ext.{w} A (R.obj B) n) :
    extAdj adj A B n x = (x.mapExactFunctor L).comp (Ext.mk₀ (adj.counit.app B)) (add_zero n) :=
  rfl

lemma extAdj_comp_mk₀ {A : C} {B B' : D} (g : B ⟶ B') {n : ℕ} (x : Ext.{w} A (R.obj B) n) :
    extAdj adj A B' n (x.comp (Ext.mk₀ (R.map g)) (add_zero n)) =
      (extAdj adj A B n x).comp (Ext.mk₀ g) (add_zero n) := by
  simp only [extAdj_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  congr 2
  exact adj.counit.naturality g

lemma extAdj_mk₀ {A : C} {B : D} (f : A ⟶ R.obj B) :
    extAdj adj A B 0 (Ext.mk₀ f) = Ext.mk₀ ((adj.homEquiv A B).symm f) := by
  simp [extAdj_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Adjunction.homEquiv_counit]

lemma extAdj_zero_bijective (A : C) (B : D) : Function.Bijective (extAdj adj A B 0) := by
  have h : (extAdj adj A B 0) ∘ Ext.mk₀ = Ext.mk₀ ∘ (adj.homEquiv A B).symm :=
    funext (extAdj_mk₀ adj)
  rw [← Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective A (R.obj B)), h]
  exact (Ext.mk₀_bijective _ _).comp (adj.homEquiv A B).symm.bijective

variable [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- The morphism of short complexes from `L (R S)` to `S` given by the counit on each term. -/
@[simps]
def counitShortComplex (S : ShortComplex D) : (S.map R).map L ⟶ S where
  τ₁ := adj.counit.app S.X₁
  τ₂ := adj.counit.app S.X₂
  τ₃ := adj.counit.app S.X₃
  comm₁₂ := (adj.counit.naturality S.f).symm
  comm₂₃ := (adj.counit.naturality S.g).symm

lemma extAdj_comp_extClass {A : C} {S : ShortComplex D} (hS : S.ShortExact) {n : ℕ}
    (x : Ext.{w} A (S.map R).X₃ n) :
    extAdj adj A S.X₁ (n + 1) (x.comp (hS.map_of_exact R).extClass rfl) =
      (extAdj adj A S.X₃ n x).comp hS.extClass rfl := by
  have hnat := ((hS.map_of_exact R).map_of_exact L).extClass_naturality hS
    (counitShortComplex adj S)
  show (Ext.mapExactFunctor L (x.comp (hS.map_of_exact R).extClass rfl)).comp
      (Ext.mk₀ (adj.counit.app S.X₁)) (add_zero _) =
    ((Ext.mapExactFunctor L x).comp (Ext.mk₀ (adj.counit.app S.X₃)) (add_zero n)).comp
      hS.extClass rfl
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  erw [Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega)]
  erw [hnat]
  erw [← Ext.comp_assoc _ _ _ (add_zero n) (zero_add 1) (by omega)]
  rfl

omit [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R] [HasExt C] [HasExt D] in
include adj in
lemma injective_R_obj (I : D) [Injective I] : Injective (R.obj I) :=
  Injective.injective_of_adjoint adj I

attribute [local instance] Ext.subsingleton_of_injective in

theorem extAdj_bijective [EnoughInjectives D] (A : C) (B : D) (n : ℕ) :
    Function.Bijective (extAdj adj A B n) := by
  induction n generalizing B with
  | zero => exact extAdj_zero_bijective adj A B
  | succ n hn =>
    let I : InjectivePresentation B := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective (S.map R).X₂ := injective_R_obj adj I.J
    have : Injective S.X₂ := I.injective
    have hRS := hS.map_of_exact R
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (extAdj adj A S.X₂ n) (extAdj adj A S.X₃ n) (extAdj adj A S.X₁ (n + 1))
      (by ext x; exact (extAdj_comp_mk₀ adj S.g x).symm)
      (by ext x; exact (extAdj_comp_extClass adj hS x).symm)
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' A hRS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (L.obj A) hS n (n + 1) rfl))
      (hn _).surjective (hn _)
      (fun x₁ ↦ Ext.covariant_sequence_exact₁ _ hRS x₁ (by subsingleton) rfl)
      (fun y₁ ↦ Ext.covariant_sequence_exact₁ _ hS y₁ (by subsingleton) rfl)

end WeilConjectures.Etale


