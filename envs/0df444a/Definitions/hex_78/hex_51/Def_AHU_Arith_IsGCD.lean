-- Prove2me | Definitions.hex_78.hex_51.Def_AHU_Arith_IsGCD
-- name    : AHU_Arith_IsGCD
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:38.133425+00:00
-- url     : https://prove2.me/theorems/78517d09-d20a-5cdd-b2ba-a162efb8219e
-- title:
--   Greatest common divisor of two integers (§8.8 Definition)
-- statement:
--   A positive integer $g$ is a greatest common divisor $\mathrm{GCD}(a_0,a_1)$ of $a_0$ and $a_1$ if (1) $g$ divides both $a_0$ and $a_1$, and (2) every divisor of both $a_0$ and $a_1$ divides $g$.
--
--   **Formalization Note** Stated for integers `ℤ`; divisibility is `∣` in `ℤ`. The book defines it for positive $a_0,a_1$; the predicate itself makes sense for all integers.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §8.8, Definition, p. 300

import Mathlib

/-!
Greatest common divisor of two positive integers — Aho, Hopcroft & Ullman, *The Design and
Analysis of Computer Algorithms* (1974), §8.8, Definition, p. 300.
-/

namespace AHU.Arith

/-- Definition (p. 300): a positive integer `g` is a greatest common divisor `GCD(a₀, a₁)` of the
integers `a₀, a₁` if (1) `g` divides both `a₀` and `a₁`, and (2) every divisor of both `a₀` and
`a₁` divides `g`. -/
def IsGCD (a₀ a₁ g : ℤ) : Prop :=
  0 < g ∧ g ∣ a₀ ∧ g ∣ a₁ ∧ ∀ c : ℤ, c ∣ a₀ → c ∣ a₁ → c ∣ g

end AHU.Arith


