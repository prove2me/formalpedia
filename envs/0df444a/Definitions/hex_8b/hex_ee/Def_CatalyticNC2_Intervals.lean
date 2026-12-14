-- Prove2me | Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
-- name    : CatalyticNC2_Intervals
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T08:14:55.79662+00:00
-- url     : https://prove2.me/theorems/8beed143-b4e9-52c0-8358-6b08d9f58ea1
-- title:
--   Unions of at most $k$ physical intervals, cyclic orders and their arcs
-- statement:
--   This file fixes the vocabulary of the Balanced-Order Lemma. Positions are natural numbers in their usual order, called the physical order.
--
--   1. A finite set $S$ of positions is a **union of at most $k$ physical intervals** when there are $k$ pairs $(a_j,b_j)$ with
--
--   $$S=\bigcup_{j=1}^{k}\{a_j,a_j+1,\dots,b_j-1\}.$$
--
--   A block with $b_j\le a_j$ is empty, and blocks may overlap or touch, so the definition says "at most $k$", not "exactly $k$".
--
--   2. A function $\sigma$ on natural numbers is a **cyclic order** of a finite set $X$ with $N$ elements when $\sigma(0),\dots,\sigma(N-1)$ lists the elements of $X$ without repetition. The list is read cyclically.
--
--   3. The **arc** of length $m$ starting at index $q$ is the set $\{\sigma((q+i)\bmod N):0\le i<m\}$ of $m$ cyclically consecutive elements.
--
--   These notions are used to state that a set of matrix positions can be split along a cyclic order into halves that stay simple.
--
--   **Formalization Note** Intervals are half-open, $[a_j,b_j)$. The cyclic order is represented by a function on all natural numbers; only its values on $0,\dots,N-1$ matter.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 3 to 4, Section 2 (physical order, physical intervals, cyclic ordering, consecutive arcs) and Lemma 2.1

import Mathlib

namespace CatalyticNC2

/-- `S` is a union of at most `k` physical intervals, that is, of `k` blocks
`{a, a+1, …, b-1}` of consecutive positions. Blocks may be empty or overlap. -/
def IsUnionOfIntervals (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ I : Fin k → ℕ × ℕ, S = Finset.univ.biUnion fun j => Finset.Ico (I j).1 (I j).2

/-- `σ` lists the elements of `X` without repetition as `σ 0, …, σ (|X| - 1)`.
Read cyclically, this is a cyclic ordering of `X`. -/
def IsCyclicOrder (σ : ℕ → ℕ) (X : Finset ℕ) : Prop :=
  Set.BijOn σ (Finset.range X.card) X

/-- The arc of `len` cyclically consecutive elements `σ q, σ (q+1), …` of the
cyclic list `σ 0, …, σ (N - 1)`, indices taken modulo `N`. -/
def cyclicArc (σ : ℕ → ℕ) (N q len : ℕ) : Finset ℕ :=
  (Finset.range len).image fun i => σ ((q + i) % N)

end CatalyticNC2


