-- Prove2me | Definitions.hex_a6.hex_50.Def_WeilConjectures_CurveTrace_LccAction
-- name    : WeilConjectures_CurveTrace_LccAction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:09.603062+00:00
-- url     : https://prove2.me/theorems/a650b850-5bdc-5026-942c-daee9f788ae7
-- title:
--   A representation from an action on coefficients
-- statement:
--   `representationOfCoeffAction ρ h1 hmul`: a monoid action $G\to\operatorname{Aut}(M)$ on a $\mathbb Z/n$-module $M$, unital and multiplicative, as a $\mathbb Z/n$-linear representation.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_db.hex_08.Def_WeilConjectures_CurveTrace_LccPush

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A representation from an action on coefficients -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale.LocConstU

variable {n : ℕ} {M G : Type*} [AddCommGroup M] [Monoid G]

/-- A multiplicative action by additive automorphisms as a `ZMod n`-linear representation. -/
def representationOfCoeffAction [Module (ZMod n) M] (ρ : G → M ≃+ M)
    (h1 : ρ 1 = AddEquiv.refl M) (hmul : ∀ g h, ρ (g * h) = (ρ h).trans (ρ g)) :
    Representation (ZMod n) G M where
  toFun g := (ρ g).toAddMonoidHom.toZModLinearMap n
  map_one' := by
    ext x
    simp [h1]
  map_mul' g h := by
    ext x
    simp [hmul]

variable {U : Scheme.{0}} {L : SmallEtaleAbelianSheaf U}

end WeilConjectures.CurveTrace


