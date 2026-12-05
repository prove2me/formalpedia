-- Prove2me | Definitions.hex_7a.hex_35.Def_WeilConjectures_CurveTrace_TraceDerivedDescent
-- name    : WeilConjectures_CurveTrace_TraceDerivedDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:28:25.887562+00:00
-- url     : https://prove2.me/theorems/7a3556d1-2919-5aa6-b138-31fdd246dbcb
-- title:
--   Derived pullback along a self-map over the base
-- statement:
--   `derivedDescentIso`: for $f$ with $\pi\circ f=\pi$, $Lf^{*}L\pi^{*}\cong L\pi^{*}$ on derived categories of sheaves of $\mathbb Z/n$-modules.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_45.Def_WeilConjectures_CurveTrace_TraceCoefficientDerivedPullback
import Definitions.hex_06.hex_7c.Def_WeilConjectures_CurveTrace_TraceCoefficientDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived pullback along a self-map over the base -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
open CoefficientComplex.Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {X Y : Scheme.{0}}
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
variable (π : Y ⟶ X) (f : End Y) (h : f ≫ π = π)

/-- Derived pullback along a self-map over the base. -/
def derivedDescentIso :
    coefficientDerivedPullback n π ⋙ coefficientDerivedPullback n f ≅
      coefficientDerivedPullback n π :=
  derivedCompIso (coefficientPullback n π) (coefficientPullback n f) ≪≫
    derivedNatIso (coefficientDescentIso n π f h)

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (c : X ⟶ Spec (.of k))
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal


