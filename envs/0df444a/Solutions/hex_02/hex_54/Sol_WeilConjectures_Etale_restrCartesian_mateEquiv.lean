-- Prove2me | solution 1 for WeilConjectures.Etale.restrCartesian_mateEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:57:00.982465+00:00
-- url     : https://prove2.me/submissions/2c08c544-4f36-4857-a0aa-4385f03453c5

import Mathlib
import Definitions.hex_05.hex_5d.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPushforward
import Theorems.hex_e6.hex_cc.Thm_WeilConjectures_Etale_smallEtalePushforwardExchange_hom_eq_bcTheta
import Theorems.hex_21.hex_2c.Thm_WeilConjectures_Homological_mateEquiv_eq_of_unit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrCartesian_mateEquiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso)

open private WeilConjectures.Etale.TraceFlat.restrCartesian_transpose from Definitions.hex_05.hex_5d.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPushforward

namespace WeilConjectures.Homological

section MateUnit

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]
  {G : C ⥤ E}
  {H : D ⥤ F}

end MateUnit

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

section Aux

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A]

variable [EnoughInjectives B]

end Aux

section Faisceaux

variable {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
  (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)

/-- The open restriction isomorphism is the mate of the exchange of pushforwards -/
theorem _root_.solution :
    (mateEquiv (restrAdj jP) (restrAdj jV)).symm (smallEtalePushforwardExchange H.w).hom =
      (restrCartesianPushforwardIso jV g r jP H.flip).hom := by
  apply (mateEquiv (restrAdj jP) (restrAdj jV)).injective
  rw [Equiv.apply_symm_apply, smallEtalePushforwardExchange_hom_eq_bcTheta H]
  refine (mateEquiv_eq_of_unit (restrAdj jP) (restrAdj jV) _ _ fun c ↦ ?_).symm
  exact WeilConjectures.Etale.TraceFlat.restrCartesian_transpose jV g r jP H.flip c

end Faisceaux

section Abstrait

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  [EnoughInjectives A]
  [EnoughInjectives B]
  [EnoughInjectives C]
  [EnoughInjectives D]
  {F : A ⥤ B}
  {J : B ⥤ D}
  {I : A ⥤ C}
  {G : C ⥤ D}
  {RI : C ⥤ A}
  {RJ : D ⥤ B}
  [F.Additive]
  [J.Additive]
  [I.Additive]
  [G.Additive]
  [RI.Additive]
  [RJ.Additive]
  [PreservesFiniteLimits J]
  [PreservesFiniteColimits J]
  [PreservesFiniteLimits I]
  [PreservesFiniteColimits I]
  [I.PreservesInjectiveObjects]
  [RI.PreservesInjectiveObjects]
  [G.PreservesInjectiveObjects]
  [F.PreservesInjectiveObjects]

end Abstrait

variable {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
  (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)

end WeilConjectures.Etale
end

end
