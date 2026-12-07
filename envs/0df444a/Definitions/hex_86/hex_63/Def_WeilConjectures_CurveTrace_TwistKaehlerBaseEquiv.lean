-- Prove2me | Definitions.hex_86.hex_63.Def_WeilConjectures_CurveTrace_TwistKaehlerBaseEquiv
-- name    : WeilConjectures_CurveTrace_TwistKaehlerBaseEquiv
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:13.562255+00:00
-- url     : https://prove2.me/theorems/866372ba-607b-55d8-b986-d8e0eb7ade2e
-- title:
--   Kähler differentials do not change over a formally unramified extension of the base
-- statement:
--   For rings $k\to E\to A$ with $E$ formally unramified over $k$, the canonical map $\Omega_{A/k}\to\Omega_{A/E}$ is an isomorphism of $A$-modules (`kaehlerUnramifiedBaseEquiv`), by the exact sequence $A\otimes_E\Omega_{E/k}\to\Omega_{A/k}\to\Omega_{A/E}\to0$ with $\Omega_{E/k}=0$.
-- source:
--   Standard (first fundamental exact sequence of Kähler differentials). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Kähler differentials do not change over a formally unramified extension of the base -/

noncomputable section
set_option autoImplicit false
open KaehlerDifferential
namespace WeilConjectures.CurveTrace.Twist
variable (k E A : Type*) [CommRing k] [CommRing E] [CommRing A]
  [Algebra k E] [Algebra k A] [Algebra E A] [IsScalarTower k E A]
  [Algebra.FormallyUnramified k E]

/-- `Ω[A⁄k] ≃ₗ[A] Ω[A⁄E]` for `E` formally unramified over `k`. -/
def kaehlerUnramifiedBaseEquiv : Ω[A⁄k] ≃ₗ[A] Ω[A⁄E] := by
  apply LinearEquiv.ofBijective (KaehlerDifferential.map k E A A)
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rw [← KaehlerDifferential.range_mapBaseChange k E A]
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  · exact KaehlerDifferential.map_surjective k E A
end WeilConjectures.CurveTrace.Twist


