-- Prove2me | Definitions.hex_26.hex_85.Def_LucknerPhilpott2026_Defs
-- name    : LucknerPhilpott2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:03:07.047022+00:00
-- url     : https://prove2.me/theorems/2685c1a1-ce88-549b-bc9b-ebc23330f146
-- title:
--   Translated unit sensitivity, Sierpiński, Riesel and Brier numbers
-- statement:
--   Definitions used by Luckner and Philpott (2026).
--
--   1. $N$ is **composite** if $N>1$ and $N$ is not prime.
--   2. For $d,c,n\in\mathbb N$, $\mathrm{translate}(d,c,n)=n\cdot10^d-(n\cdot10^d \bmod 10)+c$: append $d$ zeros to $n$ and replace the unit digit by $c$.
--   3. A positive integer $n$ is **$d$-translated unit sensitive** (Definition 3) if for every digit $c<10$ with $\mathrm{translate}(d,c,n)\ne n$, the number $\mathrm{translate}(d,c,n)$ is composite. For $d=0$ this is unit sensitivity (Definition 2).
--   4. An odd $k$ is a **Sierpiński number** if $k\cdot2^n+1$ is composite for all $n\ge0$, a **Riesel number** if $k\cdot2^n-1$ is composite for all $n\ge0$, and a **Brier number** if it is both.
--
--   **Formalization Note** `translate` uses natural-number subtraction, which is exact here because $n\cdot10^d\bmod 10\le n\cdot10^d$.
-- source:
--   T. Luckner, R. J. Philpott, d-Translated Unit Sensitive Primes, arXiv:2607.25910v1 (28 Jul 2026), https://arxiv.org/abs/2607.25910 pp. 3-4: Definitions 2 and 3; Sierpinski, Riesel and Brier numbers (Introduction).

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Parity

namespace LucknerPhilpott2026

/-- `N` is composite: `N > 1` and `N` is not prime. -/
def IsComposite (N : ℕ) : Prop := 1 < N ∧ ¬ N.Prime

/-- Append `d` zeros to `n` (multiply by `10^d`) and replace the unit digit by `c`. -/
def translate (d c n : ℕ) : ℕ := n * 10 ^ d - (n * 10 ^ d) % 10 + c

/-- Definition 3 (Luckner–Philpott 2026): the positive integer `n` is `d`-translated unit
sensitive if appending `d` zeros to `n` and changing the unit digit to any digit `c ∈ {0,…,9}`
gives a composite number, whenever the result is not `n` itself. For `d = 0` this is unit
sensitivity (Definition 2). -/
def IsTranslatedUnitSensitive (d n : ℕ) : Prop :=
  0 < n ∧ ∀ c : ℕ, c < 10 → translate d c n ≠ n → IsComposite (translate d c n)

/-- A Sierpiński number: an odd `k` with `k·2^n + 1` composite for every `n ≥ 0`. -/
def IsSierpinski (k : ℕ) : Prop := Odd k ∧ ∀ n : ℕ, IsComposite (k * 2 ^ n + 1)

/-- A Riesel number: an odd `k` with `k·2^n − 1` composite for every `n ≥ 0`. -/
def IsRiesel (k : ℕ) : Prop := Odd k ∧ ∀ n : ℕ, IsComposite (k * 2 ^ n - 1)

/-- A Brier number: both a Sierpiński number and a Riesel number. -/
def IsBrier (k : ℕ) : Prop := IsSierpinski k ∧ IsRiesel k

end LucknerPhilpott2026


