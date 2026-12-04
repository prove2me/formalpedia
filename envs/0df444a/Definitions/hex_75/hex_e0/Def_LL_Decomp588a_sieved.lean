-- Prove2me | Definitions.hex_75.hex_e0.Def_LL_Decomp588a_sieved
-- name    : LL_Decomp588a_sieved
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:33:09.307167+00:00
-- url     : https://prove2.me/theorems/75e065e5-2998-5f88-97e1-09b841264bb0
-- title:
--   Elements of a finite set free of primes below $z$
-- statement:
--   For a finite set $s$ of natural numbers, a natural number $n$ and a real $z$, the subset of $a\in s$ such that no prime $p$ with $p<z$ and $p\nmid n$ divides $a$; with $n=1$ these are the elements of $s$ with no prime factor below $z$.

import Mathlib

namespace LL_Decomp588a.Sieve565

noncomputable section

open Finset Real
attribute [local instance] Classical.propDecidable

def sieved (s : Finset ℕ) (n : ℕ) (z : ℝ) : Finset ℕ :=
  s.filter (fun a => ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬ p ∣ n → ¬ p ∣ a)

end

end LL_Decomp588a.Sieve565


