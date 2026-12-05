-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedBaseChange_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:35.789014+00:00
-- url     : https://prove2.me/submissions/0e014689-2523-44a4-9f64-8daad4de98eb

import Mathlib
import Theorems.hex_be.hex_8a.Thm_WeilConjectures_Homological_isIso_postExactComparison
import Theorems.hex_6a.hex_00.Thm_WeilConjectures_Homological_postExactComparison_comp_exactLeftDerivedBaseChange
import Theorems.hex_b4.hex_11.Thm_WeilConjectures_Homological_postExactComparison_shift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedBaseChange_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.Homological.isIso_postExactComparison

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus rho_shift_app rfShift)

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

/-- The derived base change map commutes with shifts -/
theorem _root_.solution (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
    (K : DerivedCategory.Plus A) :
    (exactLeftDerivedBaseChange adj₁ adj₂ ε).app (K⟦(1 : ℤ)⟧) ≫
        P'.rightDerivedFunctorPlus.map (((pullPlus L₁).commShiftIso (1 : ℤ)).hom.app K) ≫
        (rfShift P').app ((pullPlus L₁).obj K) =
      (pullPlus L₂).map ((rfShift P).app K) ≫
        ((pullPlus L₂).commShiftIso (1 : ℤ)).hom.app (P.rightDerivedFunctorPlus.obj K) ≫
        ((exactLeftDerivedBaseChange adj₁ adj₂ ε).app K)⟦(1 : ℤ)⟧' := by
  have hρ := congr_app (postExactComparison_comp_exactLeftDerivedBaseChange (P := P) (L₂ := L₂)
    adj₁ adj₂ ε)
  rw [← cancel_epi ((postExactComparison P L₂).app (K⟦(1 : ℤ)⟧))]
  have h1 := hρ (K⟦(1 : ℤ)⟧)
  have h2 := hρ K
  simp only [NatTrans.comp_app] at h1 h2
  rw [reassoc_of% h1, rho_shift_app, reassoc_of% (postExactComparison_shift P L₂ K),
    ← Functor.map_comp, h2]
end Homological
end WeilConjectures
end

end
