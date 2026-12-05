-- Prove2me | Definitions.hex_1f.hex_32.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforwardHeavy
-- name    : WeilConjectures_CurveTrace_TraceCoefficientPushforwardHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:26:00.604665+00:00
-- url     : https://prove2.me/theorems/1f32185d-4e63-534b-a8bd-1dd25f37044e
-- title:
--   Integral pushforward of $\mathbb Z/n$-module sheaves is exact
-- statement:
--   For $g$ integral, $g_*$ on sheaves of $\mathbb Z/n$-modules preserves finite colimits (instance `coefficientPushforward_finiteColimits`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward

attribute [local instance] WeilConjectures.CurveTrace.CoefficientFibre.fibreAbPush_rightAdjoint WeilConjectures.CurveTrace.CoefficientFibre.fibreAbPush_additive

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Integral pushforward of $\mathbb Z/n$-module sheaves is exact -/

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

/-- Pushforward along an integral morphism preserves finite colimits. Registered as an instance. -/
instance coefficientPushforward_finiteColimits [IsIntegralHom g] :
    PreservesFiniteColimits (coefficientPushforward n g) := by
  letI : ReflectsColimitsOfSize.{0,0} (forgetFunctor X n) := fullyFaithful_reflectsColimits _
  letI : ReflectsFiniteColimits (forgetFunctor X n) :=
    ReflectsColimitsOfSize.reflectsFiniteColimits (forgetFunctor X n)
  letI : PreservesFiniteColimits (coefficientPushforward n g ⋙ forgetFunctor X n) :=
    preservesFiniteColimits_of_natIso (coefficientPushforwardForgetIso n g).symm
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forgetFunctor X n)

end WeilConjectures.CurveTrace.CoefficientFibre


