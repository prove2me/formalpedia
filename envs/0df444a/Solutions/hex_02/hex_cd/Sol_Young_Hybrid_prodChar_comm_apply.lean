-- Prove2me | solution 1 for Young.Hybrid.prodChar_comm_apply
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:48.446454+00:00
-- url     : https://prove2.me/submissions/04690269-8852-45f5-83cf-2387ad04e870

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Theorems.hex_ad.hex_a7.Thm_Young_Hybrid_prodChar_apply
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

theorem solution {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p)
    (n : ℕ) : prodChar ψ χ n = prodChar χ ψ n := by
  rw [prodChar_apply, prodChar_apply, mul_comm]
