-- Prove2me | Definitions.hex_d5.hex_d2.Def_Sublemma_Rem_oeis_a308649
-- name    : Sublemma_Rem_oeis_a308649
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:22:56.178979+00:00
-- url     : https://prove2.me/theorems/d5d2548d-cc6c-5ab6-89e8-b517d9661e4e
-- title:
--   Helpers for oeis:a308649
-- statement:
--   Lean definitions for A308649: consecutive primes forming a triangle of area 2.
--
--   Source: https://oeis.org/A308649
-- source:
--   https://oeis.org/A308649

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Dickson's conjecture for linear forms. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (c b : Fin k → ℤ), (∀ i, 1 ≤ c i) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (c i * m + b i)) →
      Set.Infinite {m : ℕ | ∀ i, 0 < c i * m + b i ∧ (c i * m + b i).natAbs.Prime}

/-- prime(k), as an integer (0-indexed). -/
noncomputable def P (k : ℕ) : ℤ := (Nat.nth Nat.Prime k : ℤ)

/-- Twice the signed area of the triangle with vertices (prime(k), prime(k+1)),
(prime(k+2), prime(k+3)), (prime(k+4), prime(k+5)). -/
noncomputable def det (k : ℕ) : ℤ :=
  (P (k + 2) - P k) * (P (k + 5) - P (k + 1)) - (P (k + 4) - P k) * (P (k + 3) - P (k + 1))

/-- The terms of A308649. -/
def terms : Set ℕ :=
  {p | ∃ k : ℕ, p = Nat.nth Nat.Prime k ∧ ((|det k| : ℤ) : ℚ) / 2 = 2}

end Problem


