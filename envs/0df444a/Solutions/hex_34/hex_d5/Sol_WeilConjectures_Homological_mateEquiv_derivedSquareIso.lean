-- Prove2me | solution 1 for WeilConjectures.Homological.mateEquiv_derivedSquareIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:36:21.368448+00:00
-- url     : https://prove2.me/submissions/473011a3-3b51-4bed-8258-1cce636dc8c5

import Mathlib
import Theorems.hex_eb.hex_70.Thm_WeilConjectures_Homological_mateEquiv_derivedSquareIso_Q
import Theorems.hex_21.hex_2c.Thm_WeilConjectures_Homological_mateEquiv_eq_of_unit
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mateEquiv_derivedSquareIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)

namespace WeilConjectures.Homological

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

end

section

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

end

section Mate

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)

/-- Mates of exact adjunctions lift to derived categories -/
theorem _root_.solution (α : G ⋙ L₂ ≅ L₁ ⋙ H) (β : R₁ ⋙ G ≅ H ⋙ R₂)
    (hβ : mateEquiv a₁ a₂ α.hom = β.hom) :
    mateEquiv (exactDerivedAdjunction a₁) (exactDerivedAdjunction a₂) (derivedSquareIso α).hom =
      (derivedSquareIso β).hom := by
  refine mateEquiv_eq_of_unit _ _ _ _ fun c ↦ ?_
  let τ₁ : G.mapDerivedCategory ⟶
      (L₁.mapDerivedCategory ⋙ H.mapDerivedCategory) ⋙ R₂.mapDerivedCategory :=
    Functor.whiskerRight (exactDerivedAdjunction a₁).unit G.mapDerivedCategory ≫
      Functor.whiskerLeft L₁.mapDerivedCategory (derivedSquareIso β).hom
  let τ₂ : G.mapDerivedCategory ⟶
      (L₁.mapDerivedCategory ⋙ H.mapDerivedCategory) ⋙ R₂.mapDerivedCategory :=
    Functor.whiskerLeft G.mapDerivedCategory (exactDerivedAdjunction a₂).unit ≫
      Functor.whiskerRight (derivedSquareIso α).hom R₂.mapDerivedCategory
  have h : τ₁ = τ₂ := Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (fun K ↦ mateEquiv_derivedSquareIso_Q a₁ a₂ α β hβ K)
  exact congrArg (fun τ ↦ τ.app c) h

end Mate

end WeilConjectures.Homological
end

end
