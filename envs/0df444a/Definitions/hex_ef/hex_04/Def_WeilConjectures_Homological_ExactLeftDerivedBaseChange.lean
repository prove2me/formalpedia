-- Prove2me | Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange
-- name    : WeilConjectures_Homological_ExactLeftDerivedBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:38:45.217027+00:00
-- url     : https://prove2.me/theorems/ef042216-15ec-5b99-959b-ce583d3047a2
-- title:
--   The abstract derived base change map
-- statement:
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive $P$, $P'$ with right derived functors on $D^+$, and an exchange isomorphism $\varepsilon:R_1P\cong P'R_2$. `exactLeftDerivedBaseChange adj₁ adj₂ ε` is the map $L_2^+\circ RP\to RP'\circ L_1^+$ on $D^+$: the mate, for the derived adjunctions $L_i^+\dashv RR_i$, of the isomorphism $RR_1\circ RP\cong RP'\circ RR_2$ induced by $\varepsilon$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The abstract derived base change map -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus)

namespace WeilConjectures.Homological

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [CategoryTheory.EnoughInjectives A] [CategoryTheory.EnoughInjectives B] [CategoryTheory.EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

/-- The derived base change map `RP ⋙ L₂⁺ ⟶ L₁⁺ ⋙ RP'`: the mate of the derived exchange `rightDerivedExchange ε`. -/
def exactLeftDerivedBaseChange (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂) :
    P.rightDerivedFunctorPlus ⋙ pullPlus L₂ ⟶ pullPlus L₁ ⋙ P'.rightDerivedFunctorPlus :=
  (mateEquiv (exactLeftDerivedRightAdjunction adj₁) (exactLeftDerivedRightAdjunction adj₂)).symm
    (rightDerivedExchange ε).hom

end WeilConjectures.Homological


