-- Prove2me | Definitions.hex_81.hex_45.Def_WeilConjectures_CurveTrace_TraceCoefficientDerivedPullback
-- name    : WeilConjectures_CurveTrace_TraceCoefficientDerivedPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:26:09.284166+00:00
-- url     : https://prove2.me/theorems/8145863c-a1a0-53dd-a1fd-a7a0b9067cd1
-- title:
--   Derived pullback of $\mathbb Z/n$-module sheaves
-- statement:
--   `coefficientDerivedPullback n j`: the pullback $j^{*}$ on derived categories of sheaves of $\mathbb Z/n$-modules, defined termwise since $j^{*}$ is exact.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 36.2 (tag 03Q1): $f^{-1}$ is exact and $(f^{-1}G)_{\bar x}=G_{f(\bar x)}$, p. 48. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived pullback of $\mathbb Z/n$-module sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
open CoefficientComplex.Coefficients
variable (n : ℕ) {X Y : Scheme.{0}}
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
/-- Pullback of `ZMod n`-module sheaves on derived categories. -/
def coefficientDerivedPullback (j : Y ⟶ X) :
    DerivedCategory (Sheaves X n) ⥤ DerivedCategory (Sheaves Y n) :=
  (coefficientPullback n j).mapDerivedCategory

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal


