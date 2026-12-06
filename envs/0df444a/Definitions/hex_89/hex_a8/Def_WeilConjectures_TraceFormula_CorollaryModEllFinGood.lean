-- Prove2me | Definitions.hex_89.hex_a8.Def_WeilConjectures_TraceFormula_CorollaryModEllFinGood
-- name    : WeilConjectures_TraceFormula_CorollaryModEllFinGood
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:46:59.343154+00:00
-- url     : https://prove2.me/theorems/89a82387-21ef-5ef7-867e-685e3b756792
-- title:
--   Objects with finite Hom groups out of a fixed object in all shifts, and their stability under triangles
-- statement:
--   In a pretriangulated category, `FinGood V X` means that $\operatorname{Hom}(V,X[k])$ is finite for every $k\in\mathbb Z$. It is invariant under isomorphism and shift, holds for zero objects, and the middle vertex of a distinguished triangle is `FinGood` when the outer ones are (from the exact Hom sequence, and finiteness of the middle term of an exact sequence of abelian groups with finite ends). In a derived category: if a property $P$ of objects, invariant under isomorphism, implies `FinGood` for the objects $A[-n]$ of degree $n$, then every object concentrated in a single degree whose cohomology satisfies $P$ is `FinGood`.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Objects with finite Hom groups out of a fixed object in all shifts, and their stability under triangles -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.ModEll

lemma finite_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {a : A →+ B} {b : B →+ C} (hab : Function.Exact a b) [Finite A] [Finite C] : Finite B := by
  let σ : Set.range b → B := fun z ↦ z.2.choose
  have hσ : ∀ z, b (σ z) = z := fun z ↦ z.2.choose_spec
  refine Finite.of_surjective (fun p : Set.range b × A ↦ σ p.1 + a p.2) (fun y ↦ ?_)
  have h : b (y - σ ⟨b y, y, rfl⟩) = 0 := by rw [map_sub, hσ, sub_self]
  obtain ⟨v, hv⟩ := (hab _).1 h
  exact ⟨(⟨b y, y, rfl⟩, v), by simp only [hv, add_sub_cancel]⟩

section General

variable {𝒞 : Type*} [Category* 𝒞]

lemma finite_hom_of_iso {W X Y : 𝒞} (e : X ≅ Y) (h : Finite (W ⟶ X)) : Finite (W ⟶ Y) :=
  Finite.of_equiv _ ((Iso.refl W).homCongr e)

lemma finite_hom_of_iso_source {W W' X : 𝒞} (e : W ≅ W') (h : Finite (W ⟶ X)) :
    Finite (W' ⟶ X) :=
  Finite.of_equiv _ (e.homCongr (Iso.refl X))

end General

section Triang

variable {𝒞 : Type*} [Category* 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] (V : 𝒞)

/-- `Hom(V, X⟦k⟧)` is finite for every integer `k`. -/
def FinGood (X : 𝒞) : Prop := ∀ k : ℤ, Finite (V ⟶ X⟦k⟧)

variable {V}

omit [HasZeroObject 𝒞] [Preadditive 𝒞] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] in
theorem FinGood.of_iso {X Y : 𝒞} (e : X ≅ Y) (h : FinGood V X) : FinGood V Y := fun k ↦
  finite_hom_of_iso ((shiftFunctor 𝒞 k).mapIso e) (h k)

omit [HasZeroObject 𝒞] [Preadditive 𝒞] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] in
theorem FinGood.shift {X : 𝒞} (h : FinGood V X) (m : ℤ) : FinGood V (X⟦m⟧) := fun k ↦
  finite_hom_of_iso ((shiftFunctorAdd 𝒞 m k).app X) (h (m + k))

omit [HasZeroObject 𝒞] [Preadditive 𝒞] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] in

theorem FinGood.finite {X : 𝒞} (h : FinGood V X) : Finite (V ⟶ X) :=
  finite_hom_of_iso ((shiftFunctorZero 𝒞 ℤ).app X) (h 0)

omit [HasZeroObject 𝒞] [Pretriangulated 𝒞] in

theorem FinGood.of_isZero {X : 𝒞} (hX : IsZero X) : FinGood V X := fun k ↦ by
  have : Subsingleton (V ⟶ X⟦k⟧) :=
    ⟨fun a b ↦ ((shiftFunctor 𝒞 k).map_isZero hX).eq_of_tgt a b⟩
  infer_instance

theorem FinGood.of_triangle (T : Triangle 𝒞) (hT : T ∈ distTriang 𝒞) (h₁ : FinGood V T.obj₁)
    (h₃ : FinGood V T.obj₃) : FinGood V T.obj₂ := by
  intro k
  let S := (Triangle.shiftFunctor 𝒞 k).obj T
  have hS : S ∈ distTriang 𝒞 := Triangle.shift_distinguished T hT k
  have : Finite (V ⟶ S.obj₁) := h₁ k
  have : Finite (V ⟶ S.obj₃) := h₃ k
  have hex : Function.Exact (Preadditive.rightComp V S.mor₁) (Preadditive.rightComp V S.mor₂) := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ S hS y hy
      exact ⟨x, hx.symm⟩
    · rintro ⟨x, rfl⟩
      change (x ≫ S.mor₁) ≫ S.mor₂ = 0
      rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hS, comp_zero]
  exact finite_of_exact hex

end Triang

section Bounded

open DerivedCategory

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
  (V : DerivedCategory 𝒜) (P : 𝒜 → Prop)

theorem FinGood.of_single (hPi : ∀ {A B : 𝒜}, (A ≅ B) → P A → P B)
    (hP : ∀ (A : 𝒜) (n : ℤ), P A → FinGood V ((singleFunctor 𝒜 n).obj A))
    (X : DerivedCategory 𝒜) (a : ℤ) [X.IsGE a] [X.IsLE a]
    (hX : P ((homologyFunctor 𝒜 a).obj X)) : FinGood V X := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X a
  have hY : P Y := hPi ((homologyFunctor 𝒜 a).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso 𝒜 a).app Y) hX
  exact (hP Y a hY).of_iso e.symm

end Bounded

end WeilConjectures.TraceFormula.ModEll


