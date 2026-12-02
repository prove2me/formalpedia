-- Prove2me | Definitions.hex_41.hex_b5.Def_Erdos1950_Defs
-- name    : Erdos1950_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:34:54.943458+00:00
-- url     : https://prove2.me/theorems/41b5d4de-bda4-5a8d-8f9d-df30c8829e23
-- title:
--   Representation count $f(n)$ and positive lower density
-- statement:
--   Two notions used throughout Erdős (1950).
--
--   1. For a natural number $n$, the **representation count**
--   $$f(n) = \#\{(k,p)\in\mathbb N\times\mathbb N : p \text{ prime},\ 2^k+p=n\}$$
--   counts the ways of writing $n$ as a power of two (exponent $k\ge 0$) plus a prime. The set is finite, since $2^k\le n$ and $p\le n$.
--
--   2. A set $S\subseteq\mathbb N$ has **positive lower density** if there are a real $c>0$ and $N\in\mathbb N$ such that for every natural $x\ge N$,
--   $$\#\{n\le x : n\in S\}\ \ge\ c\,x .$$
--   This is the sense of "positive density" in the paper's opening paragraph.
--
--   **Formalization Note** $f$ is `repCount`, defined with `Set.ncard`; positive lower density is `HasPosLowerDensity`.
-- source:
--   P. Erdos, On integers of the form 2^k + p and some related problems, Summa Brasil. Math. 2, Fasc. 8 (1950), 113-123, https://www.renyi.hu/~p_erdos/1950-07.pdf p. 113 (definition of f(n) and of positive density, opening paragraph).

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic

namespace Erdos1950

/-- `f(n)`: the number of pairs `(k, p)` with `k ≥ 0`, `p` prime and `2^k + p = n`. -/
noncomputable def repCount (n : ℕ) : ℕ :=
  Set.ncard {kp : ℕ × ℕ | kp.2.Prime ∧ 2 ^ kp.1 + kp.2 = n}

/-- A set of natural numbers has positive lower density: for some `c > 0`, the number of
its elements `≤ x` is at least `c x` for all sufficiently large `x`. -/
def HasPosLowerDensity (S : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x → c * x ≤ ({n | n ≤ x ∧ n ∈ S} : Set ℕ).ncard

end Erdos1950


