-- Prove2me | solution 1 for Young.Hybrid.card_primitive_prime_ge
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:38:04.516705+00:00
-- url     : https://prove2.me/submissions/1670e02d-8df9-404d-ab2e-c6df96700031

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

















/-- A non-principal character to a prime modulus is primitive. -/
theorem isPrimitive_of_ne_one {p : ℕ} (hp : p.Prime) {ψ : DirichletCharacter ℂ p} (h : ψ ≠ 1) :
    ψ.IsPrimitive := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases hp.eq_one_or_self_of_dvd _ (DirichletCharacter.conductor_dvd_level ψ) with h1 | h1
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h1) h
  · exact h1





end Young.Hybrid



open Finset
open Young
open Young.Hybrid

open scoped Classical in
/-- There are at least `p - 2` primitive characters mod a prime `p`. -/
theorem solution {p : ℕ} (hp : p.Prime) :
    (p : ℝ) - 2 ≤ ((univ : Finset (DirichletCharacter ℂ p)).filter (·.IsPrimitive)).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p
  rw [Nat.card_eq_fintype_card, Nat.totient_prime hp] at h
  have hsub : (univ : Finset (DirichletCharacter ℂ p)).erase 1 ⊆
      (univ : Finset (DirichletCharacter ℂ p)).filter (·.IsPrimitive) := by
    intro ψ hψ
    rw [mem_erase] at hψ
    exact mem_filter.2 ⟨mem_univ _, isPrimitive_of_ne_one hp hψ.1⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ, h] at hc
  have : (((p - 1 - 1 : ℕ)) : ℝ) ≥ (p : ℝ) - 2 := by
    have := hp.two_le
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; linarith
  exact this.le.trans (by exact_mod_cast hc)
