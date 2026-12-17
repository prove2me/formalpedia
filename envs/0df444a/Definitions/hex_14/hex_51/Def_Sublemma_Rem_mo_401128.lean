-- Prove2me | Definitions.hex_14.hex_51.Def_Sublemma_Rem_mo_401128
-- name    : Sublemma_Rem_mo_401128
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:11.977616+00:00
-- url     : https://prove2.me/theorems/1451df6e-9237-582e-a594-3eb71d3fefa4
-- title:
--   Helpers for mo:401128
-- statement:
--   Lean definitions for Is the (left or right) Bol property isotopy-invariant?.
--
--   Source: https://mathoverflow.net/questions/401128
-- source:
--   https://mathoverflow.net/questions/401128

import Mathlib

set_option autoImplicit false

namespace Problem

universe u v

/-- `(L, mul, e)` is a loop. -/
structure IsLoop {L : Type u} (mul : L → L → L) (e : L) : Prop where
  one_mul : ∀ x, mul e x = x
  mul_one : ∀ x, mul x e = x
  left_div : ∀ a b, ∃! x, mul a x = b
  right_div : ∀ a b, ∃! y, mul y a = b

/-- The left Bol identity `(x(yx))z = x(y(xz))`. -/
def LeftBol {L : Type u} (mul : L → L → L) : Prop :=
  ∀ x y z, mul (mul x (mul y x)) z = mul x (mul y (mul x z))

/-- The right Bol identity `((zx)y)x = z((xy)x)`. -/
def RightBol {L : Type u} (mul : L → L → L) : Prop :=
  ∀ x y z, mul (mul (mul z x) y) x = mul z (mul (mul x y) x)

/-- `(α, β, γ)` is an isotopy from `(L, mul)` to `(M, mul')`. -/
def IsIsotopy {L : Type u} {M : Type v} (mul : L → L → L) (mul' : M → M → M)
    (α β γ : L ≃ M) : Prop :=
  ∀ x y, γ (mul x y) = mul' (α x) (β y)

end Problem


