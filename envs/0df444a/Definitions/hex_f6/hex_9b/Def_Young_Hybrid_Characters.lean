-- Prove2me | Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
-- name    : Young_Hybrid_Characters
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:25:11.187602+00:00
-- url     : https://prove2.me/theorems/f69bed89-6499-53df-b957-59a30b9925ae
-- title:
--   Young hybrid large sieve: Characters definitions
-- statement:
--   Definitions for module `Characters` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.prodChar`: The character $n \mapsto  \chi (n) \psi (n)$ mod $qp$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Characters.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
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

/-- The character `n ↦ χ(n) ψ(n)` mod `qp`. -/
noncomputable def prodChar {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p) :
    DirichletCharacter ℂ (q * p) :=
  DirichletCharacter.changeLevel (dvd_mul_right q p) χ *
    DirichletCharacter.changeLevel (dvd_mul_left p q) ψ





















end Young.Hybrid


