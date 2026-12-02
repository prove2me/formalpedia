-- Prove2me | Definitions.hex_83.hex_e1.Def_Prove2MeTypeB
-- name    : Prove2MeTypeB
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-01T21:26:51.95603+00:00
-- url     : https://prove2.me/theorems/83e1ce8d-463b-5799-83be-10b7e5a4e596
-- title:
--   Ferroni–Pagaria–Vecchi type B real-rootedness and interlacing — definitions
-- statement:
--   The type A polynomials start with 1 at indices zero and one and follow the first quadratic recurrence of Theorem 4.10. The type B polynomials start with 1 at index zero and follow the two-sum recurrence of Theorem 4.11, including the power-of-two factor in the mixed term.
-- source:
--   Ferroni–Pagaria–Vecchi, arXiv:2603.01956v3, Conjecture 4.13 and Theorems 4.10–4.11, https://arxiv.org/html/2603.01956v3#S4.SS4

import Mathlib

namespace Prove2MeTypeB

open Polynomial

noncomputable def typeA : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => typeA (n+1) + X * ∑ j : Fin n,
      C (Nat.choose (n+1) (j.val+2) : ℝ) *
        typeA (j.val+2) * typeA (n-j.val)
termination_by n => n
decreasing_by all_goals omega

noncomputable def typeB : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => typeB n +
      X * (∑ j : Fin n, C (Nat.choose n (j.val+1) : ℝ) *
        typeB (j.val+1) * typeB (n-(j.val+1))) +
      X * (∑ j : Fin (n-1), C ((Nat.choose n (j.val+2) : ℝ) * 2^(j.val+2)) *
        typeA (j.val+2) * typeB (n+1-(j.val+2)))
termination_by n => n
decreasing_by all_goals omega

end Prove2MeTypeB


