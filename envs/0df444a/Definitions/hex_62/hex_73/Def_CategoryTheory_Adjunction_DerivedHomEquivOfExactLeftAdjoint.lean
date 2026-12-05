-- Prove2me | Definitions.hex_62.hex_73.Def_CategoryTheory_Adjunction_DerivedHomEquivOfExactLeftAdjoint
-- name    : CategoryTheory_Adjunction_DerivedHomEquivOfExactLeftAdjoint
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:21.038197+00:00
-- url     : https://prove2.me/theorems/627354fe-8e89-5d64-bb9a-1013cac5a0dd
-- title:
--   Adjunction $F\dashv RG$ on bounded-below derived categories for an exact left adjoint
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ and $G:\mathcal D\to\mathcal C$ be functors between abelian categories with $F\dashv G$, $F$ exact (additive, preserving finite limits and colimits) and $\mathcal D$ with enough injectives. For $K\in D^+(\mathcal C)$ and $L\in D^+(\mathcal D)$, `Adjunction.derivedHomEquiv_of_exact_leftAdjoint adj K L` is a bijection $$\operatorname{Hom}_{D^+(\mathcal D)}(F K,L)\cong\operatorname{Hom}_{D^+(\mathcal C)}(K,R^+G\,L),$$ where $F$ is applied termwise and $R^+G$ is the right derived functor on bounded-below complexes.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 19.1 (tag 07A6), p. 37. Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 30.3 (tag 09T5), p. 97. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d4.hex_2c.Def_WeilConjectures_Etale_PullbackIntegerConstantCanonicalIso
import Definitions.hex_8d.hex_8a.Def_WeilConjectures_Homological_ExactLeftDerivedRightAdjunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Adjunction $F\dashv RG$ on bounded-below derived categories for an exact left adjoint -/

set_option autoImplicit false

noncomputable section

universe u v w u1 v1 w1

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)


section General

variable {C : Type u} {D : Type u1} [Category.{v} C] [Category.{v1} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w1} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [EnoughInjectives D]

/-- For an adjunction `F ⊣ G` with `F` exact, morphisms `F K ⟶ L` in the bounded-below derived category correspond to morphisms `K ⟶ R⁺G L`. -/
def CategoryTheory.Adjunction.derivedHomEquiv_of_exact_leftAdjoint (adj : F ⊣ G)
    (K : DerivedCategory.Plus C) (L : DerivedCategory.Plus D) :
    ((pullPlus F).obj K ⟶ L) ≃ (K ⟶ G.rightDerivedFunctorPlus.obj L) := by
  exact WeilConjectures.Homological.exactLeftDerivedHomEquiv adj K L

end General

section Comparison

variable {C : Type u} {D : Type u1} [Category.{v} C] [Category.{v1} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w1} D]

end Comparison

section Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance cohomologyPushforwardRightAdjoint {X S : Scheme.{u}} (f : X ⟶ S) :
    (smallEtalePushforward f).IsRightAdjoint :=
  (smallEtalePullbackPushforwardAdjunction f).isRightAdjoint

local instance cohomologyPushforwardAdditive {X S : Scheme.{u}} (f : X ⟶ S) :
    (smallEtalePushforward f).Additive :=
  CategoryTheory.Functor.additive_of_preserves_binary_products _

end Etale


