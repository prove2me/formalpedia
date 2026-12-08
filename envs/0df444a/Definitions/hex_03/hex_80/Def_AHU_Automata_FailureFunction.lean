-- Prove2me | Definitions.hex_03.hex_80.Def_AHU_Automata_FailureFunction
-- name    : AHU_Automata_FailureFunction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:52:34.534165+00:00
-- url     : https://prove2.me/theorems/038063fb-0faa-5eb6-a1d1-a538edba867c
-- title:
--   The failure function of a pattern and Algorithm 9.2
-- statement:
--   For a pattern $y=b_1b_2\cdots b_l$ the **failure function** is defined for $1\le j\le l$ by: $f(j)$ is the largest $s<j$ such that $b_1b_2\cdots b_s$ is a suffix of $b_1b_2\cdots b_j$; if there is no such $s\ge1$, then $f(j)=0$.
--
--   **Algorithm 9.2** (input $y=b_1\cdots b_l$, $l\ge1$; output the failure function) runs the program of Fig. 9.14:
--   1. $f(1)\leftarrow0$;
--   2. for $j\leftarrow2$ until $l$ do
--   3. $i\leftarrow f(j-1)$;
--   4. while $b_j\ne b_{i+1}$ and $i>0$ do $i\leftarrow f(i)$;
--   5. if $b_j\ne b_{i+1}$ and $i=0$ then $f(j)\leftarrow0$
--   6. else $f(j)\leftarrow i+1$.
--
--   **Formalization Note** The pattern is a list `y`; $b_k$ is `y[k-1]?`. `failure y j` is `Nat.findGreatest` of the predicate "$s<j$ and `y.take s` is a suffix of `y.take j`" below $j$ ($s=0$ always qualifies). `algorithm_9_2 y` is the table after the program has run; entries other than $f(1),\dots,f(l)$ are never assigned and read as $0$. The `while` loop of line 4 is run with a step budget of $j$ iterations; it never needs more than $j-2$, so the budget does not change the program's result (and Theorem 9.6, which asserts the output equals the failure function, would be false if it did).
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §9.3, p. 330 (failure function) and p. 332 (Algorithm 9.2, Fig. 9.14)

import Mathlib

/-!
The failure function of a pattern and Algorithm 9.2, which computes it — Aho, Hopcroft & Ullman,
*The Design and Analysis of Computer Algorithms* (1974), §9.3, p. 330 (definition of `f`),
p. 332 (Algorithm 9.2, Fig. 9.14).

The pattern `y = b₁b₂⋯b_l` is a list `y : List I`; the book's 1-based symbol `b_k` is `y[k-1]?`
(an `Option I`, `some b_k` for `1 ≤ k ≤ l`).  Prefixes are `y.take s = b₁⋯b_s`.
-/

namespace AHU.Automata

variable {I : Type} [DecidableEq I]

/-- The failure function `f` of the pattern `y = b₁⋯b_l` (p. 330): for `1 ≤ j ≤ l`, `f(j)` is the
largest `s < j` such that `b₁b₂⋯b_s` is a suffix of `b₁b₂⋯b_j`; if there is no such `s ≥ 1`, then
`f(j) = 0` (the empty prefix `s = 0` is always a suffix, so this is the largest `s ≤ j` with
`s < j` and `b₁⋯b_s` a suffix of `b₁⋯b_j`). -/
def failure (y : List I) (j : ℕ) : ℕ :=
  Nat.findGreatest (fun s => s < j ∧ y.take s <:+ y.take j) j

/-- Line 4 of Fig. 9.14, the loop `while b_j ≠ b_{i+1} and i > 0 do i ← f(i)`, run on the
current table `f` from the value `i`.  The first argument is a step budget (fuel); the caller
gives the budget `j`, and `b_j = y[j-1]?`, `b_{i+1} = y[i]?`. -/
def algorithm_9_2_while (y : List I) (f : ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | fuel + 1, i =>
      if y[j - 1]? ≠ y[i]? ∧ 0 < i then algorithm_9_2_while y f j fuel (f i) else i

/-- The body of the `for` loop of Fig. 9.14 for one value of `j` (lines 3–6), given the table
`f` computed so far:
3. `i ← f(j − 1)`;
4. `while b_j ≠ b_{i+1} and i > 0 do i ← f(i)`;
5. `if b_j ≠ b_{i+1} and i = 0 then f(j) ← 0`
6. `else f(j) ← i + 1`.
The value returned is the new entry `f(j)`. -/
def algorithm_9_2_body (y : List I) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  let i := algorithm_9_2_while y f j j (f (j - 1))
  if y[j - 1]? ≠ y[i]? ∧ i = 0 then 0 else i + 1

/-- **Algorithm 9.2** (p. 332, Fig. 9.14): computing the failure function of `y = b₁⋯b_l`,
`l ≥ 1`.
1. `f(1) ← 0`;
2. `for j ← 2 until l do` (lines 3–6, `algorithm_9_2_body`).
The result is the table `f` after the program has run; its entries `f(1), …, f(l)` are the output
(entries outside `1, …, l` are never assigned and read as `0`). -/
def algorithm_9_2 (y : List I) : ℕ → ℕ :=
  (List.range' 2 (y.length - 1)).foldl
    (fun f j => Function.update f j (algorithm_9_2_body y f j))
    (Function.update (fun _ => 0) 1 0)

end AHU.Automata


