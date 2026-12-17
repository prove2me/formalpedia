-- Prove2me | Definitions.hex_f2.hex_16.Def_Sublemma_Rem_oeis_a195562
-- name    : Sublemma_Rem_oeis_a195562
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:44.934484+00:00
-- url     : https://prove2.me/theorems/f216acaa-bb56-5923-98b8-78e9fc386145
-- title:
--   Helpers for oeis:a195562
-- statement:
--   Lean definitions for OEIS A195562: denominators of Pythagorean approximations to 1/4.
--
--   Source: https://oeis.org/A195562
-- source:
--   https://oeis.org/A195562

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The numerator and denominator after the first n partial quotients.
The empty continued fraction is represented by (1,0). -/
noncomputable def conv (r : ℝ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 =>
    let p := conv ((r-⌊r⌋₊)⁻¹) n
    (⌊r⌋₊*p.1+p.2,p.1)
termination_by n => n

noncomputable def pair (n : ℕ) := conv ((1+Real.sqrt 17)/4) n

def reduced (p : ℕ × ℕ) : ℕ :=
  (2*(p.1*p.2)) / Nat.gcd (2*(p.1*p.2)) (p.1^2-p.2^2)

noncomputable def a (n : ℕ) := if n=0 then 0 else reduced (pair n)

def recurrence : Prop := ∀ n : ℕ, 1 ≤ n →
  a (n+9)+a n = 65*a (n+6)+65*a (n+3)

open PowerSeries

def generatingFunction : Prop :=
  ((X^9-65*X^6-65*X^3+1) : PowerSeries ℤ)*PowerSeries.mk (fun n => (a n : ℤ)) =
    X*(X^6+24*X^5+40*X^4-2*X^3+40*X^2+24*X+1)

end Problem


