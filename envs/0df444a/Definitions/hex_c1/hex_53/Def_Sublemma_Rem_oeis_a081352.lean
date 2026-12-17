-- Prove2me | Definitions.hex_c1.hex_53.Def_Sublemma_Rem_oeis_a081352
-- name    : Sublemma_Rem_oeis_a081352
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:26.540365+00:00
-- url     : https://prove2.me/theorems/c1534c27-8474-5a9e-842a-7e297a63ce20
-- title:
--   Helpers for oeis:a081352
-- statement:
--   Lean definitions for Sublemma.OEIS.oeis_a081352.
--
--   Source: https://oeis.org/A081352
-- source:
--   https://oeis.org/A081352

import Mathlib

set_option autoImplicit false

namespace Problem

/-- La Haye's perturbation on numerator-denominator pairs. -/
def f (a b D : ℕ) : ℚ := (a:ℚ)/b + (Nat.gcd a b:ℚ)/D

/-- Compare the fraction values, then the original numerators when values tie. -/
def before (a b c d : ℕ) : Prop := a*d < c*b ∨ (a*d=c*b ∧ a<c)

def preserves (n D : ℕ) : Prop :=
  ∀ a b c d : ℕ, 0<a → a<b → b≤n → 0<c → c<d → d≤n →
    (before a b c d ↔ f a b D < f c d D)

/-- The piecewise conjectured least denominator. -/
def threshold (n : ℕ) : ℕ :=
  if n%2=0 then (n-2)*(n-1)+1 else n*(n-3)+1

end Problem


