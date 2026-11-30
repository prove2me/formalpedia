-- Prove2me | solution 1 for ClassNumberFormula.sum_chi_at_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:25:35.973086+00:00
-- url     : https://prove2.me/submissions/1c5c7bfb-a716-4179-b2bb-6a7f5ffe47fd

import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

open Finset

theorem solution {N : ℕ} (χ : DirichletCharacter ℂ N)
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ∑ d ∈ (p ^ k).divisors, χ d = ∑ j ∈ range (k + 1), χ (p ^ j) := by
  simpa using (Nat.sum_divisors_prime_pow (f := fun d : ℕ => χ d) hp : _)
