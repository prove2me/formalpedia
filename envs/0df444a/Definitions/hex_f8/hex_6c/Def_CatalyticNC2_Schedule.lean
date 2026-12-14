-- Prove2me | Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
-- name    : CatalyticNC2_Schedule
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T07:58:10.780192+00:00
-- url     : https://prove2.me/theorems/f86caf7d-ce0d-5688-bd25-ba3639996fa4
-- title:
--   The descent-and-ascent call schedule on banks, abstractly
-- statement:
--   This file gives an abstract model of the memory and the call schedule of the batch translator of Section 4.
--
--   The **state** consists of a buffer $R$ in a vector space $V$ (the writable register that every source call shifts by the hidden vector $h$) and one **bank** $Y_j$ in a vector space $\beta$ for each level $j\in\mathbb{N}$. For a top level $d$, the banks $Y_1,\dots,Y_{d-1}$ are the interior catalytic banks and $Y_d$ is the caller's output bank.
--
--   Let $A_j(Y,v)$ be the level-$j$ operator applied to child-bank contents $Y$ and a vector $v$. One **step at level $j$** does the following, with $Y=Y_{j-1}$ the current content of the bank below:
--
--   1. add $A_j(Y,0)+A_j(Y,R)$ into bank $j$;
--   2. make one source call, which replaces $R$ by $R+h$;
--   3. add $A_j(Y,R)$, with the new $R$, into bank $j$.
--
--   The **level-$m$ pass** performs the steps at levels
--   $$m,\ m-1,\ \dots,\ 2,\ 1,\ 2,\ \dots,\ m$$
--   in this order, so it makes $2m-1$ source calls. The **full schedule** for top level $d$ is the level-$d$ pass followed by the level-$(d-1)$ pass.
--
--   The model keeps only what the restoration argument uses: which bank each step reads, which bank it writes, and when the buffer changes.
--
--   **Formalization Note** All banks share one type $\beta$ and bank $0$ exists but is only read by steps at level $1$. The operators $A_j$ are arbitrary functions here; the hypotheses that make the schedule work (affine in $v$, the pivot identity, the base level) are stated in the theorem that uses this file.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 7, Section 4, paragraphs "Evaluating an affine function in one source call" and "The general d-level algorithm"

import Mathlib

namespace CatalyticNC2

/-- The memory of one batch translator: the shared writable buffer `buf` (the
register `R` that source calls act on) and one bank per level. For a top level
`d`, banks `1, …, d - 1` are the interior catalytic banks and bank `d` is the
caller's output bank. -/
structure SchedState (V β : Type*) where
  buf : V
  bank : ℕ → β

variable {V β : Type*} [AddCommGroup V] [AddCommGroup β]

/-- One step of the schedule at level `j`, built around a single source call.
`A j Y v` is the level-`j` operator on child-bank contents `Y` and a vector `v`.
With `Y` the current content of bank `j - 1` and `R` the current buffer, the step
adds `A j Y 0 + A j Y R` into bank `j`, then the source call replaces the buffer by
`R + h`, then the step adds `A j Y (R + h)` into bank `j`. -/
def schedStep (A : ℕ → β → V → β) (h : V) (j : ℕ) (s : SchedState V β) :
    SchedState V β where
  buf := s.buf + h
  bank := Function.update s.bank j
    (s.bank j + (A j (s.bank (j - 1)) 0 + A j (s.bank (j - 1)) s.buf) +
      A j (s.bank (j - 1)) (s.buf + h))

/-- The levels visited by the level-`m` pass, in order:
`m, m - 1, …, 2, 1, 2, …, m`. -/
def passLevels (m : ℕ) : List ℕ :=
  ((List.range m).map fun i => m - i) ++ ((List.range (m - 1)).map fun i => i + 2)

/-- The full schedule for top level `d`: the level-`d` pass followed by the
level-`(d - 1)` pass. -/
def fullSchedule (d : ℕ) : List ℕ := passLevels d ++ passLevels (d - 1)

/-- Run the steps for a list of levels, left to right. -/
def runLevels (A : ℕ → β → V → β) (h : V) (levels : List ℕ) (s : SchedState V β) :
    SchedState V β :=
  levels.foldl (fun s j => schedStep A h j s) s

end CatalyticNC2


