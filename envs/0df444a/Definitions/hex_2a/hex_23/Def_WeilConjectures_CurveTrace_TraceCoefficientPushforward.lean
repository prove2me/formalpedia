-- Prove2me | Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward
-- name    : WeilConjectures_CurveTrace_TraceCoefficientPushforward
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:24:37.777709+00:00
-- url     : https://prove2.me/theorems/2a23e7a4-5b79-5775-96dd-0a8c6b6c3b18
-- title:
--   Pushforward of $\mathbb Z/n$-module sheaves
-- statement:
--   Sheaves of $\mathbb Z/n$-modules are identified with abelian sheaves killed by $n$; `strictPushforward`, `coefficientPushforward n g`: the pushforward $g_*$, additive and left exact (instances), with `coefficientPushforwardForgetIso` computing it on underlying abelian sheaves.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward of $\mathbb Z/n$-module sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientFibre
open CoefficientComplex.Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (n : ℕ) {X Y : Scheme.{0}} (g : Y ⟶ X)

local instance fibreAbPush_rightAdjoint : (smallEtalePushforward g).IsRightAdjoint :=
  (smallEtalePullbackPushforwardAdjunction g).isRightAdjoint
local instance fibreAbPush_additive : (smallEtalePushforward g).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Pushforward of abelian sheaves killed by `n`. -/
def strictPushforward : StrictSheaves Y n ⥤ StrictSheaves X n where
  obj F := ⟨(smallEtalePushforward g).obj F.obj,
    TorsionActions.mapKilled (smallEtalePushforward g) n F.obj F.property⟩
  map f := ObjectProperty.homMk ((smallEtalePushforward g).map f.hom)
  map_id F := by
    apply ObjectProperty.hom_ext
    exact (smallEtalePushforward g).map_id F.obj
  map_comp f h := by
    apply ObjectProperty.hom_ext
    exact (smallEtalePushforward g).map_comp f.hom h.hom

/-- That pushforward is additive. Registered as an instance. -/
instance strictPushforward_additive : (strictPushforward n g).Additive where
  map_add {F H} f h := by
    apply ObjectProperty.hom_ext
    exact (smallEtalePushforward g).map_add (f := f.hom) (g := h.hom)

/-- Pushforward of `ZMod n`-module sheaves. -/
def coefficientPushforward : Sheaves Y n ⥤ Sheaves X n :=
  (toStrict Y n ⋙ strictPushforward n g) ⋙ (equivalence X n).inverse

/-- Pushforward of `ZMod n`-module sheaves on underlying abelian sheaves. -/
def coefficientPushforwardForgetIso : coefficientPushforward n g ⋙ forgetFunctor X n ≅
    forgetFunctor Y n ⋙ smallEtalePushforward g :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (toStrict Y n ⋙ strictPushforward n g)
      (FrameClass.DerivedLocal.inverseForgetIso n (Y := X))

/-- Pushforward preserves finite limits. Registered as an instance. -/
instance coefficientPushforward_finiteLimits : PreservesFiniteLimits (coefficientPushforward n g) := by
  letI : ReflectsLimitsOfSize.{0,0} (forgetFunctor X n) := fullyFaithful_reflectsLimits _
  letI : ReflectsFiniteLimits (forgetFunctor X n) :=
    { reflects J _ _ := reflectsLimitsOfShape_of_reflectsLimits J (forgetFunctor X n) }
  letI : PreservesFiniteLimits (coefficientPushforward n g ⋙ forgetFunctor X n) :=
    preservesFiniteLimits_of_natIso (coefficientPushforwardForgetIso n g).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forgetFunctor X n)

/-- Pushforward is additive. Registered as an instance. -/
instance coefficientPushforward_additive : (coefficientPushforward n g).Additive :=
  Functor.additive_of_preserves_binary_products _

end WeilConjectures.CurveTrace.CoefficientFibre


