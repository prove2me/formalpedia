-- Prove2me | Definitions.hex_fe.hex_d2.Def_WeilConjectures_TraceFormula_TriangulatedHomBijectivity
-- name    : WeilConjectures_TraceFormula_TriangulatedHomBijectivity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T15:48:39.476821+00:00
-- url     : https://prove2.me/theorems/fed2dfbe-6611-5999-9dff-149536356606
-- title:
--   Objects on which a triangulated functor is bijective on morphism groups from shifts of a fixed object
-- statement:
--   Let $\Phi:\mathcal C\to\mathcal D$ be a triangulated functor between pretriangulated categories and $V\in\mathcal C$.
--   - $\Phi$ induces additive maps $\operatorname{Hom}(W,X)\to\operatorname{Hom}(\Phi W,\Phi X)$.
--   - $X$ is **good** (`ΦGood Φ V X`) if $\operatorname{Hom}(V[n],X[k])\to\operatorname{Hom}(\Phi(V[n]),\Phi(X[k]))$ is bijective for all $n,k\in\mathbb Z$.
--   - Bijectivity on $\operatorname{Hom}(W,-)$ is invariant under isomorphism of the target; good objects are stable under isomorphism and shift, and for a good $X$ the map on $\operatorname{Hom}(V[n],X)$ is bijective.
--   - In a derived category $D(\mathcal A)$: if $\operatorname{single}_n(A)$ is good for every $A$ satisfying an isomorphism-invariant property $P$ and every $n$, then every object concentrated in one degree $a$ whose cohomology in degree $a$ satisfies $P$ is good.
--
--   These are the first steps of a dévissage by distinguished triangles, used with $\Phi$ the exact inverse image to a closed fibre and $V=\mathbb Z$, where $\operatorname{Hom}(\mathbb Z,X[q])=H^q$.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Objects on which a triangulated functor is bijective on morphism groups from shifts of a fixed object -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

section Good

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated] (V : 𝒞)

/-- The additive map `Hom(W, X) → Hom(Φ W, Φ X)` induced by `Φ`. -/
def mapHom (W X : 𝒞) : (W ⟶ X) →+ (Φ.obj W ⟶ Φ.obj X) where
  toFun f := Φ.map f
  map_zero' := Φ.map_zero _ _
  map_add' f g := Φ.map_add

/-- `X` is good: `Φ` is bijective on `Hom(V⟦n⟧, X⟦k⟧)` for all `n k : ℤ`. -/
def ΦGood (X : 𝒞) : Prop :=
  ∀ n k : ℤ, Function.Bijective (mapHom Φ (V⟦n⟧) (X⟦k⟧))

variable {Φ V}

theorem bijective_of_iso {W X Y : 𝒞} (e : X ≅ Y)
    (h : Function.Bijective (mapHom Φ W X)) : Function.Bijective (mapHom Φ W Y) := by
  have he : ∀ f : W ⟶ X, mapHom Φ W Y (f ≫ e.hom) = mapHom Φ W X f ≫ Φ.map e.hom := fun f ↦
    Φ.map_comp _ _
  refine ⟨fun f g hfg ↦ ?_, fun g ↦ ?_⟩
  · have : mapHom Φ W X (f ≫ e.inv) = mapHom Φ W X (g ≫ e.inv) := by
      simp only [mapHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Functor.map_comp] at hfg ⊢
      rw [hfg]
    simpa using h.1 this
  · obtain ⟨f, hf⟩ := h.2 (g ≫ Φ.map e.inv)
    refine ⟨f ≫ e.hom, ?_⟩
    rw [he, hf, Category.assoc, ← Φ.map_comp, e.inv_hom_id, Φ.map_id, Category.comp_id]

theorem ΦGood.of_iso {X Y : 𝒞} (e : X ≅ Y) (h : ΦGood Φ V X) : ΦGood Φ V Y := fun n k ↦
  bijective_of_iso ((shiftFunctor 𝒞 k).mapIso e) (h n k)

theorem ΦGood.shift {X : 𝒞} (h : ΦGood Φ V X) (m : ℤ) : ΦGood Φ V (X⟦m⟧) := fun n k ↦
  bijective_of_iso ((shiftFunctorAdd 𝒞 m k).app X) (h n (m + k))

theorem ΦGood.bij {X : 𝒞} (h : ΦGood Φ V X) (n : ℤ) :
    Function.Bijective (mapHom Φ (V⟦n⟧) X) :=
  bijective_of_iso ((shiftFunctorZero 𝒞 ℤ).app X) (h n 0)

end Good

section Bounded

open DerivedCategory

variable {𝒜 𝒟 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* 𝒟]
  [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒟] (Φ : DerivedCategory 𝒜 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]
  (V : DerivedCategory 𝒜) (P : 𝒜 → Prop)

theorem ΦGood.of_single (hPi : ∀ {A B : 𝒜}, (A ≅ B) → P A → P B)
    (hP : ∀ (A : 𝒜) (n : ℤ), P A → ΦGood Φ V ((singleFunctor 𝒜 n).obj A))
    (X : DerivedCategory 𝒜) (a : ℤ) [X.IsGE a] [X.IsLE a]
    (hX : P ((homologyFunctor 𝒜 a).obj X)) : ΦGood Φ V X := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X a
  have hY : P Y := hPi ((homologyFunctor 𝒜 a).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso 𝒜 a).app Y) hX
  exact (hP Y a hY).of_iso e.symm

end Bounded

end WeilConjectures.TraceFormula.Proj


