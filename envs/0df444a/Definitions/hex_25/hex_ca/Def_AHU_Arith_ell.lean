-- Prove2me | Definitions.hex_25.hex_ca.Def_AHU_Arith_ell
-- name    : AHU_Arith_ell
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:38.0242+00:00
-- url     : https://prove2.me/theorems/25cae142-fee7-58ec-baf8-301751e881a6
-- title:
--   The index l(i) of a polynomial remainder sequence (§8.9)
-- statement:
--   For polynomials $a_0,a_1$ over a field with remainder sequence $a_0,a_1,\dots$, $l(i)$ is the unique integer with $\mathrm{DEG}(a_{l(i)})>i\ge\mathrm{DEG}(a_{l(i)+1})$ (defined when $\mathrm{DEG}(a_0)>i$).
--
--   **Formalization Note** `ell a₀ a₁ i` is the least $j$ with $\mathrm{DEG}(a_{j+1})\le i$, $\mathrm{DEG}(0)=-\infty$ (`Polynomial.degree`). When $\mathrm{DEG}(a_0)>i$ it is the book's $l(i)$. Thresholds are natural numbers: the book's real thresholds such as $n/2$ compare with integer degrees, so $l(n/2)=l(\lfloor n/2\rfloor)$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §8.9, p. 303

import Mathlib
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq

/-!
The index `l(i)` of a polynomial remainder sequence — Aho, Hopcroft & Ullman, *The Design and
Analysis of Computer Algorithms* (1974), §8.9, p. 303.

"Let `l(i)` be the unique integer such that `DEG(a_{l(i)}) > i` and `DEG(a_{l(i)+1}) ≤ i`."
Here `a₀, a₁, …` is the remainder sequence of polynomials `a₀, a₁` over a field, `DEG(0) = −∞`
(`Polynomial.degree`, valued in `WithBot ℕ`), and the threshold `i` is a natural number: the
book's thresholds `n/2`, `⌈(n ± k)/2⌉` compare with integer degrees, so `DEG ≤ n/2` is
`DEG ≤ ⌊n/2⌋`.

`ell a₀ a₁ i` is the least `j` with `DEG(a_{j+1}) ≤ i`.  When `DEG(a₀) > i` (the case in which the
book uses `l(i)`) this is the book's `l(i)`: the degrees of the nonzero terms strictly decrease
and the sequence reaches `0` (degree `−∞`), so the least such `j` exists, `DEG(a_j) > i` holds by
minimality for `j ≥ 1` and by assumption for `j = 0`, and it is the only such index.
-/

namespace AHU.Arith

open Polynomial

variable {K : Type*} [Field K]

/-- `l(i)` for the remainder sequence of `(a₀, a₁)` (p. 303): the least `j` with
`DEG(a_{j+1}) ≤ i`; equal to the unique `j` with `DEG(a_j) > i ≥ DEG(a_{j+1})` whenever
`DEG(a₀) > i`. -/
noncomputable def ell (a₀ a₁ : K[X]) (i : ℕ) : ℕ :=
  sInf {j : ℕ | (remSeq a₀ a₁ (j + 1)).degree ≤ (i : WithBot ℕ)}

end AHU.Arith


