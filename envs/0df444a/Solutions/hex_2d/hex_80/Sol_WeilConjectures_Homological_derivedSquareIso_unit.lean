-- Prove2me | solution 1 for WeilConjectures.Homological.derivedSquareIso_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:37:52.653766+00:00
-- url     : https://prove2.me/submissions/a4936dd2-3006-41df-9794-2976284fe246

import Mathlib
import Theorems.hex_34.hex_d5.Thm_WeilConjectures_Homological_mateEquiv_derivedSquareIso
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
# Solution of `WeilConjectures.Homological.derivedSquareIso_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)


namespace WeilConjectures.Homological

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

/-- Derived squares of mates and the units of derived adjunctions -/
theorem _root_.solution (α : G ⋙ L₂ ≅ L₁ ⋙ H) (β : R₁ ⋙ G ≅ H ⋙ R₂)
    (hβ : mateEquiv a₁ a₂ α.hom = β.hom) (c : DerivedCategory A) :
    G.mapDerivedCategory.map ((exactDerivedAdjunction a₁).unit.app c) ≫
        (derivedSquareIso β).hom.app (L₁.mapDerivedCategory.obj c) =
      (exactDerivedAdjunction a₂).unit.app (G.mapDerivedCategory.obj c) ≫
        R₂.mapDerivedCategory.map ((derivedSquareIso α).hom.app c) := by
  have := unit_mateEquiv (exactDerivedAdjunction a₁) (exactDerivedAdjunction a₂)
    (derivedSquareIso α).hom c
  rw [mateEquiv_derivedSquareIso a₁ a₂ α β hβ] at this
  exact this

end WeilConjectures.Homological

namespace WeilConjectures.Etale

variable {U P X U' P' X' : Scheme.{0}}
  {j : U ⟶ P}
  [IsOpenImmersion j]
  {jP : P ⟶ X}
  [IsOpenImmersion jP]
  {j' : U' ⟶ P'}
  [IsOpenImmersion j']
  {jP' : P' ⟶ X'}
  [IsOpenImmersion jP']

end WeilConjectures.Etale
end

end
