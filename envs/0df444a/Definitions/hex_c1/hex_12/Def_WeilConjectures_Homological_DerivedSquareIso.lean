-- Prove2me | Definitions.hex_c1.hex_12.Def_WeilConjectures_Homological_DerivedSquareIso
-- name    : WeilConjectures_Homological_DerivedSquareIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:26:00.058345+00:00
-- url     : https://prove2.me/theorems/c11221cd-1cf7-5c77-a960-a0a477116f15
-- title:
--   A square of exact functors on derived categories
-- statement:
--   For exact functors and an isomorphism $\alpha:F_2\circ F_1\cong F_4\circ F_3$, `derivedSquareIso α` is the isomorphism $D(F_2)\circ D(F_1)\cong D(F_4)\circ D(F_3)$: $D(F_2F_1)\cong D(F_2)D(F_1)$, $D(\alpha)$ and the inverse composition isomorphism.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A square of exact functors on derived categories -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)

namespace WeilConjectures.Homological

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

/-- The isomorphism `D(F₁) ⋙ D(F₂) ≅ D(F₃) ⋙ D(F₄)` induced by `α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄`. -/
def derivedSquareIso (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) :
    F₁.mapDerivedCategory ⋙ F₂.mapDerivedCategory ≅ F₃.mapDerivedCategory ⋙ F₄.mapDerivedCategory :=
  derivedCompIso F₁ F₂ ≪≫ derivedNatIso α ≪≫ (derivedCompIso F₃ F₄).symm

end WeilConjectures.Homological


