-- Prove2me | Definitions.hex_b3.hex_71.Def_ConsecPrimeBias_Defs
-- name    : ConsecPrimeBias_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-07T16:54:51.680849+00:00
-- url     : https://prove2.me/theorems/b3713c20-fcd9-5663-8766-2620fdbf86e5
-- title:
--   Consecutive-prime pattern counting (Lemke Oliver–Soundararajan)
-- statement:
--   The prime sequence $p_n$, the counting function $\pi(x;q,\mathbf a)=\#\{p_n\le x: p_{n+i-1}\equiv a_i\pmod q\}$ for patterns of $r$ consecutive primes, and the reversed-negated pattern $\mathbf a^{\mathrm{opp}}=(-a_r,\dots,-a_1)$. These are the objects of the Lemke Oliver–Soundararajan conjectures on consecutive-prime biases.
-- source:
--   Lemke Oliver & Soundararajan, Unexpected biases in the distribution of consecutive primes, arXiv:1603.03720 (2016), https://arxiv.org/abs/1603.03720

import Mathlib

namespace ConsecPrimeBias

open Finset

/-- The smallest prime strictly larger than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- The increasing sequence of primes, `primeSeq 0 = 2`. -/
noncomputable def primeSeq : ℕ → ℕ
  | 0 => 2
  | n + 1 => nextPrime (primeSeq n)

/-- `π(x; q, a)`: the number of occurrences of the pattern `a` among `r` consecutive
primes whose least member is at most `x`. -/
noncomputable def piConsec (x : ℝ) (q r : ℕ) (a : Fin r → ZMod q) : ℕ :=
  (Finset.filter (fun n => (primeSeq n : ℝ) ≤ x ∧
      ∀ i : Fin r, (primeSeq (n + i.val) : ZMod q) = a i)
    (Finset.range (Int.toNat (Int.floor x) + 1))).card

/-- The reversed-and-negated pattern `a^opp = (-a_r, -a_{r-1}, ..., -a_1)`. -/
def oppPattern {q r : ℕ} (a : Fin r → ZMod q) : Fin r → ZMod q :=
  fun i => -a ⟨r - 1 - i.val, by
    have := i.isLt
    omega⟩

end ConsecPrimeBias


