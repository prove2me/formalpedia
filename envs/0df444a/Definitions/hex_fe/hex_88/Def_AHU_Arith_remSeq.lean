-- Prove2me | Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq
-- name    : AHU_Arith_remSeq
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:45.175193+00:00
-- url     : https://prove2.me/theorems/fe88ef6e-f3ea-52a9-90bd-f0eea64169cf
-- title:
--   Remainder sequence of Euclid's algorithm and Euclid's output (§8.8)
-- statement:
--   For elements $a_0,a_1$ of a Euclidean domain, the **remainder sequence** is $a_0,a_1,a_2,\dots$ with $a_{i+2}=a_i \bmod a_{i+1}$ (the remainder of Euclidean division) as long as $a_{i+1}\neq 0$; $a_k$ is its last nonzero term ($a_{k+1}=0$). **Euclid's algorithm** outputs $a_k$.
--
--   **Formalization Note** The book defines the sequence for positive integers (p. 300) and, by the remark on p. 303, uses the same construction for univariate polynomials over a field (§8.9); both are Euclidean domains, with `%` the remainder in $[0,b)$ for positive integers and the remainder of degree $<\mathrm{DEG}(b)$ for polynomials. After the first zero term the sequence is continued by zeros. `EuclidOutput a₀ a₁ g` means $g=a_k$ for an index $k$ with $a_k\neq0$, $a_{k+1}=0$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §8.8, p. 300

import Mathlib

/-!
The remainder sequence of Euclid's algorithm and the output of Euclid's algorithm — Aho,
Hopcroft & Ullman, *The Design and Analysis of Computer Algorithms* (1974), §8.8, p. 300.

The book defines the remainder sequence `a₀, a₁, …, a_k` of two positive integers: for `i ≥ 2`,
`a_i` is the nonzero remainder of the division of `a_{i−2}` by `a_{i−1}`, and `a_k` divides
`a_{k−1}` exactly (`a_{k+1} = 0`).  By the remark on p. 303 the same construction is used for
univariate polynomials over a field (§8.9).  It is defined here over an arbitrary Euclidean
domain, where `a % b` is the remainder of Euclidean division: for positive integers it is the
remainder in `[0, b)`, for polynomials over a field the remainder of degree `< DEG(b)`.

Convention: the sequence is continued by `0` after its first zero term (so `a_{k+1} = 0` and all
later terms vanish); the book's sequence stops at `a_{k+1} = 0`.
-/

namespace AHU.Arith

variable {R : Type*} [EuclideanDomain R]

open Classical in
/-- The remainder sequence of `(a₀, a₁)` (p. 300): `remSeq a₀ a₁ 0 = a₀`, `remSeq a₀ a₁ 1 = a₁`,
and `a_{i+2} = a_i mod a_{i+1}` while `a_{i+1} ≠ 0`; after the first zero term every term is `0`. -/
noncomputable def remSeq (a₀ a₁ : R) : ℕ → R
  | 0 => a₀
  | 1 => a₁
  | (i + 2) => if remSeq a₀ a₁ (i + 1) = 0 then 0 else remSeq a₀ a₁ i % remSeq a₀ a₁ (i + 1)

/-- Euclid's algorithm (p. 300) outputs `g` on input `(a₀, a₁)`: `g = a_k` where `a_k` is the last
nonzero term of the remainder sequence (`a_k ≠ 0`, `a_{k+1} = 0`). -/
def EuclidOutput (a₀ a₁ g : R) : Prop :=
  ∃ k : ℕ, remSeq a₀ a₁ k ≠ 0 ∧ remSeq a₀ a₁ (k + 1) = 0 ∧ g = remSeq a₀ a₁ k

end AHU.Arith


