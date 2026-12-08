-- Prove2me | Definitions.hex_bd.hex_39.Def_AHU_Automata_Algorithm93
-- name    : AHU_Automata_Algorithm93
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:15.885468+00:00
-- url     : https://prove2.me/theorems/bd39d36a-9cda-55f6-87ab-aad4bb518eb9
-- title:
--   Algorithm 9.3: the DFA for I*y built from the failure function
-- statement:
--   **Algorithm 9.3.** Input: a pattern $y=b_1\cdots b_l$ over $I$; $b_{l+1}$ is a new symbol not equal to any symbol in $I$. 1. Use Algorithm 9.2 to construct the failure function $f$ for $y$. 2. Let $M=(S,I,\delta,0,\{l\})$ with $S=\{0,1,\dots,l\}$, no $\epsilon$-moves, and $\delta$ constructed by: for $j=1$ until $l$ do $\delta(j-1,b_j)\leftarrow j$; for each $b\in I$, $b\ne b_1$, do $\delta(0,b)\leftarrow0$; for $j=1$ until $l$ do for each $b\in I$, $b\ne b_{j+1}$, do $\delta(j,b)\leftarrow\delta(f(j),b)$.
--
--   **Formalization Note** States are `Fin (l+1)`; the program computes a table of natural numbers and $\delta(j,b)$ is the singleton of the table entry (the empty set if the entry were outside $S$, which the program never produces). $b_{l+1}$ is `y[l]? = none`, unequal to every `some b`. The inner loop "for each $b$" is a simultaneous update of row $j$; its assignments read row $f(j)\neq j$ only, so the order over $b$ is immaterial.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §9.3, Algorithm 9.3, p. 334

import Mathlib
import Definitions.hex_15.hex_f7.Def_AHU_Automata_NDFA
import Definitions.hex_03.hex_80.Def_AHU_Automata_FailureFunction

/-!
Algorithm 9.3, construction of a DFA for `I*y` — Aho, Hopcroft & Ullman, *The Design and Analysis
of Computer Algorithms* (1974), §9.3, p. 334.

Input: a pattern `y = b₁⋯b_l` over `I`; `b_{l+1}` is a new symbol not equal to any symbol of `I`
(here `b_k = y[k-1]?`, and `y[l]? = none` differs from every `some b`).  Step 1 computes the
failure function with Algorithm 9.2.  Step 2 builds `M = (S, I, δ, 0, {l})` with
`S = {0, 1, …, l}` and `δ` given by the program
```
begin
  for j = 1 until l do δ(j − 1, b_j) ← j;
  for each b in I, b ≠ b₁ do δ(0, b) ← 0;
  for j = 1 until l do
    for each b in I, b ≠ b_{j+1} do δ(j, b) ← δ(f(j), b)
end
```
-/

namespace AHU.Automata

variable {I : Type} [DecidableEq I]

/-- The table `δ(j, b)` (states as natural numbers) produced by step 2 of Algorithm 9.3 (p. 334),
with `f` the output of Algorithm 9.2 (step 1).  The three loops are run in order; the inner
`for each b in I` loop of the third loop assigns `δ(j, b) ← δ(f(j), b)` for all `b ≠ b_{j+1}`
(these assignments do not interfere, since they read row `f(j) ≠ j`).  Entries never assigned by
the program read as `0`; every entry `δ(j, b)` with `0 ≤ j ≤ l` is assigned. -/
def algorithm_9_3_table (y : List I) : ℕ → I → ℕ :=
  let f := algorithm_9_2 y
  -- for j = 1 until l do δ(j − 1, b_j) ← j
  let δ₁ : ℕ → I → ℕ := (List.range' 1 y.length).foldl
    (fun δ j => Function.update δ (j - 1) (fun b => if y[j - 1]? = some b then j else δ (j - 1) b))
    (fun _ _ => 0)
  -- for each b in I, b ≠ b₁ do δ(0, b) ← 0
  let δ₂ : ℕ → I → ℕ :=
    Function.update δ₁ 0 (fun b => if y[0]? ≠ some b then 0 else δ₁ 0 b)
  -- for j = 1 until l do for each b in I, b ≠ b_{j+1} do δ(j, b) ← δ(f(j), b)
  (List.range' 1 y.length).foldl
    (fun δ j => Function.update δ j (fun b => if y[j]? ≠ some b then δ (f j) b else δ j b))
    δ₂

/-- **Algorithm 9.3** (p. 334): the automaton `M = (S, I, δ, 0, {l})` with `S = {0, 1, …, l}`
(`Fin (l + 1)`), no `ε`-moves, `δ(j, b) = {algorithm_9_3_table y j b}`, initial state `0` and the
single final state `l`.  (A table value outside `S` would give `δ(j, b) = ∅`; the program never
produces one.) -/
def algorithm_9_3 (y : List I) : NDFA I (Fin (y.length + 1)) where
  δ s a := match a with
    | none => ∅
    | some b => {t | (t : ℕ) = algorithm_9_3_table y s b}
  s₀ := 0
  F := {Fin.last y.length}

end AHU.Automata


