-- Prove2me | Definitions.hex_47.hex_16.Def_WeilConjectures_TraceFormula_ProjDevissageGE
-- name    : WeilConjectures_TraceFormula_ProjDevissageGE
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:26:55.976315+00:00
-- url     : https://prove2.me/theorems/4716a19b-cd66-5d75-9ccb-8832b022282a
-- title:
--   Vanishing of morphism groups between bounded-above and bounded-below objects of a derived category
-- statement:
--   - For a triangulated functor $\Phi$, if both $\operatorname{Hom}(W,X)$ and $\operatorname{Hom}(\Phi W,\Phi X)$ are subsingletons, the map $\operatorname{Hom}(W,X)\to\operatorname{Hom}(\Phi W,\Phi X)$ is bijective.
--   - In a derived category $D(\mathcal C)$, if $W\in D^{\le a}$, $X\in D^{\ge b}$ and $a<b$, then $\operatorname{Hom}(W,X)$ is a subsingleton (zero).
--
--   These are used in a dévissage without upper bound, truncating an object of $D^{\ge a}$ at a level depending on the degrees considered.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Definitions.hex_fe.hex_d2.Def_WeilConjectures_TraceFormula_TriangulatedHomBijectivity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of morphism groups between bounded-above and bounded-below objects of a derived category -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

section Pointwise

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]

lemma bijective_mapHom_of_subsingleton {W X : 𝒞} (h : Subsingleton (W ⟶ X))
    (h' : Subsingleton (Φ.obj W ⟶ Φ.obj X)) : Function.Bijective (mapHom Φ W X) :=
  ⟨fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end Pointwise

section BoundedBelow

open DerivedCategory

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* ℬ] [Abelian ℬ]
  [HasDerivedCategory ℬ] (Φ : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ) [Φ.CommShift ℤ]
  [Φ.IsTriangulated] (V : DerivedCategory 𝒜) (P : 𝒜 → Prop)

lemma subsingleton_hom_of_isLE_of_isGE {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞]
    [HasDerivedCategory 𝒞] (W X : DerivedCategory 𝒞) (a b : ℤ) (h : a < b) [W.IsLE a]
    [X.IsGE b] : Subsingleton (W ⟶ X) :=
  ⟨fun f g ↦ (TStructure.t.zero f a b h).trans (TStructure.t.zero g a b h).symm⟩

end BoundedBelow

end WeilConjectures.TraceFormula.Proj


