-- Prove2me | Definitions.hex_48.hex_6a.Def_WeilConjectures_Homological_PlusSquareIso
-- name    : WeilConjectures_Homological_PlusSquareIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:54:01.869502+00:00
-- url     : https://prove2.me/theorems/486a5f97-32f8-5854-bec0-eb7720451f85
-- title:
--   Squares of exact functors on $D^+$ and the derived exchange of right adjoints
-- statement:
--   * For $\alpha:F_2\circ F_1\cong F_4\circ F_3$ of exact functors, `plusSquareIso α` is the isomorphism $F_2^+F_1^+\cong F_4^+F_3^+$ on $D^+$ induced by `derivedSquareIso α`.\n* For $\beta:G\circ R_1\cong R_2\circ H$ with $G$, $H$ exact, `exactRightBaseChangeIso β` is the isomorphism $G^+\circ RR_1\cong RR_2\circ H^+$: $R(GR_1)\cong G^+RR_1$ inverted, $R(\beta)$, $R(R_2H)\cong RR_2\circ RH$ and $RH\cong H^+$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (2.2.6) and (2.2.6.1), p. 45 ($G\circ RF$ is a right derived functor of $GF$ when $G$ is exact), and (2.1.1), pp. 38–39; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_95.hex_81.Def_WeilConjectures_Etale_RestrBaseChangeIso
import Definitions.hex_98.hex_4d.Def_WeilConjectures_Etale_RestrDerivedAdj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Squares of exact functors on $D^+$ and the derived exchange of right adjoints -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso rightDerivedCompositionNatIso rightDerivedExactNatIso rightDerivedPostExactNatIso)

namespace WeilConjectures.Homological

section Carre

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

/-- The isomorphism `F₁⁺ ⋙ F₂⁺ ≅ F₃⁺ ⋙ F₄⁺` on `D⁺` induced by `α`. -/
def plusSquareIso (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) :
    pullPlus F₁ ⋙ pullPlus F₂ ≅ pullPlus F₃ ⋙ pullPlus F₄ :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (X := pullPlus F₁ ⋙ pullPlus F₂) (Y := pullPlus F₃ ⋙ pullPlus F₄)
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedSquareIso α))

end Carre

section Echange

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  {R₁ : B ⥤ A} {G : A ⥤ C} {H : B ⥤ D} {R₂ : D ⥤ C}
  [R₁.Additive] [G.Additive] [H.Additive] [R₂.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.PreservesInjectiveObjects]

/-- The isomorphism `RR₁ ⋙ G⁺ ≅ H⁺ ⋙ RR₂` induced by `β : R₁ ⋙ G ≅ H ⋙ R₂`. -/
def exactRightBaseChangeIso (β : R₁ ⋙ G ≅ H ⋙ R₂) :
    R₁.rightDerivedFunctorPlus ⋙ pullPlus G ≅ pullPlus H ⋙ R₂.rightDerivedFunctorPlus :=
  (rightDerivedPostExactNatIso R₁ G).symm ≪≫ rightDerivedOfNatIso β ≪≫
    rightDerivedCompositionNatIso H R₂ ≪≫
    Functor.isoWhiskerRight (rightDerivedExactNatIso H) R₂.rightDerivedFunctorPlus

end Echange

end WeilConjectures.Homological


