-- Prove2me | Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayOpenNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:24:28.322311+00:00
-- url     : https://prove2.me/theorems/e3ce4f71-67a8-5e3b-beca-8cb4ae89b528
-- title:
--   Derived pushforward: composition and open base change
-- statement:
--   $R(g\circ f)_*\cong Rg_*Rf_*$, and $Rf_*$ commutes with restriction to opens of the base.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_20.Def_WeilConjectures_Etale_RfShriekAbsolute
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived pushforward: composition and open base change -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush injective_pushforward)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso)

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*`. -/
def derivedPushCompositionNatIso {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S) :
    derivedPush (f ≫ g) ≅ derivedPush f ⋙ derivedPush g := by
  let F := smallEtalePushforward f
  let G := smallEtalePushforward g
  letI : F.PreservesInjectiveObjects := ⟨fun {_} hI ↦ injective_pushforward f _⟩
  exact (rightDerivedOfNatIso (smallEtalePushforwardComp f g)).symm ≪≫
    rightDerivedCompositionNatIso F G

set_option backward.isDefEq.respectTransparency.types false in

/-- Derived pushforward commutes with restriction to an open of the base. -/
def derivedPushOpenBaseChangeNatIso {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (r : P ⟶ V) (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV]
    (H : IsPullback jP r g jV) :
    derivedPush g ⋙ pullPlus (restr jV) ≅ pullPlus (restr jP) ⋙ derivedPush r := by
  let F := smallEtalePushforward g
  let J := restr jV
  let I := restr jP
  let G := smallEtalePushforward r
  letI : PreservesFiniteLimits (shriek jP) := RfShriek.preservesFiniteLimits_shriek jP
  letI : I.PreservesInjectiveObjects := ⟨fun {_} hI ↦
    Injective.injective_of_adjoint (shriekAdj jP) _⟩
  exact (rightDerivedPostExactNatIso F J).symm ≪≫
    rightDerivedOfNatIso (restrCartesianPushforwardIso jV g r jP H.flip) ≪≫
    rightDerivedCompositionNatIso I G ≪≫
    Functor.isoWhiskerRight (rightDerivedExactNatIso I) _

end WeilConjectures.PoincareDuality.TraceFK


