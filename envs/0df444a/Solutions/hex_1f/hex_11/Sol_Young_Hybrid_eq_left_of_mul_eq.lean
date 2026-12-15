-- Prove2me | solution 1 for Young.Hybrid.eq_left_of_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:38:03.903911+00:00
-- url     : https://prove2.me/submissions/f1cdc52b-bd65-4fd3-98a6-cc4eae5416d5

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Mathlib

/-!
# Products of primitive characters to coprime moduli

For `χ` primitive mod `q` and `ψ` primitive mod `p` with `(q, p) = 1`, the character
`prodChar χ ψ` mod `qp` takes the values `χ(n) ψ(n)`, is primitive (`isPrimitive_prodChar`),
and determines `χ` and `ψ` (`prodChar_injective_left`).  Also: there are at least `p - 2`
primitive characters mod a prime `p` (`card_primitive_prime_ge`).
-/

open Finset

namespace Young.Hybrid























end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- The values `χ(n) ψ(n)` determine `χ`. -/
theorem solution {q p : ℕ} [NeZero q] (hqp : Nat.Coprime q p)
    {χ χ' : DirichletCharacter ℂ q} {ψ ψ' : DirichletCharacter ℂ p}
    (h : ∀ n : ℕ, χ n * ψ n = χ' n * ψ' n) : χ = χ' := by
  ext u
  set a := (u : ZMod q).val
  obtain ⟨z, hz⟩ := Nat.chineseRemainder hqp a 1
  have hzq : (z : ZMod q) = u := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hz.1, ZMod.natCast_zmod_val]
  have hzp : (z : ZMod p) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hz.2, Nat.cast_one]
  have := h z
  rwa [hzq, hzp, map_one, map_one, mul_one, mul_one] at this
