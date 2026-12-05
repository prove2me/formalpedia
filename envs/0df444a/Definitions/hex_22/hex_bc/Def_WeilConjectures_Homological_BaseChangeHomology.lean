-- Prove2me | Definitions.hex_22.hex_bc.Def_WeilConjectures_Homological_BaseChangeHomology
-- name    : WeilConjectures_Homological_BaseChangeHomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:54:03.407276+00:00
-- url     : https://prove2.me/theorems/22bc2d4b-6a8d-5d09-9eee-a093f55a0529
-- title:
--   The cohomological base change maps $L_2H^kRP(N[-i])\to H^kRP'(L_1N[-i])$
-- statement:
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive $P$, $P'$ with right derived functors on $D^+$, and an exchange isomorphism $\varepsilon:R_1P\cong P'R_2$. For $i,k\in\mathbb Z$ and $N$, `baseChangeHomology adj₁ adj₂ ε i k N` is $L_2H^k\cong H^kL_2^+$, followed by $H^k$ of the derived base change map at $N[-i]$ and of $RP'$ of $L_1^+(N[-i])\cong(L_1N)[-i]$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The cohomological base change maps $L_2H^kRP(N[-i])\to H^kRP'(L_1N[-i])$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso)

namespace WeilConjectures.Homological

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

/-- The map `L₂ H^k RP(N[-i]) ⟶ H^k RP'(L₁ N [-i])` induced by the derived base change map. -/
def baseChangeHomology (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (i k : ℤ) (N : A) :
    L₂.obj ((DerivedCategory.Plus.homologyFunctor C k).obj
        (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A i).obj N))) ⟶
      (DerivedCategory.Plus.homologyFunctor D k).obj
        (P'.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor B i).obj (L₁.obj N))) :=
  (exactPlusHomologyNatIso L₂ k).inv.app _ ≫
    (DerivedCategory.Plus.homologyFunctor D k).map
      ((exactLeftDerivedBaseChange adj₁ adj₂ ε).app ((DerivedCategory.Plus.singleFunctor A i).obj N)) ≫
    (DerivedCategory.Plus.homologyFunctor D k).map
      (P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ i).hom.app N))

end WeilConjectures.Homological


