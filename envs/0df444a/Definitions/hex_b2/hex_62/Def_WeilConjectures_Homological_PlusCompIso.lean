-- Prove2me | Definitions.hex_b2.hex_62.Def_WeilConjectures_Homological_PlusCompIso
-- name    : WeilConjectures_Homological_PlusCompIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:26:00.349218+00:00
-- url     : https://prove2.me/theorems/b262cc14-77fd-56e6-9486-51607ba48a9c
-- title:
--   An isomorphism of exact functors $F_3\cong F_2F_1$ on $D^+$
-- statement:
--   For exact functors and $\alpha:F_3\cong F_2\circ F_1$, `plusCompIso α` is the induced isomorphism $F_3^+\cong F_2^+\circ F_1^+$ on bounded below derived categories.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An isomorphism of exact functors $F_3\cong F_2F_1$ on $D^+$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)

namespace WeilConjectures.Homological

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  {F₁ : A ⥤ B} {F₂ : B ⥤ C} {F₃ : A ⥤ C} [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₂]
  [PreservesFiniteColimits F₂] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]

/-- The isomorphism `pullPlus F₃ ≅ pullPlus F₁ ⋙ pullPlus F₂` induced by `α : F₃ ≅ F₁ ⋙ F₂`. -/
def plusCompIso (α : F₃ ≅ F₁ ⋙ F₂) : pullPlus F₃ ≅ pullPlus F₁ ⋙ pullPlus F₂ :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedNatIso α ≪≫ (derivedCompIso F₁ F₂).symm))

end WeilConjectures.Homological


