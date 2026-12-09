-- Prove2me | Definitions.hex_b6.hex_97.Def_MindUpload_TandemTotals_ProfileFinish
-- name    : MindUpload_TandemTotals_ProfileFinish
-- status  : Definition
-- author  : @Secousses
-- created : 2026-12-09T07:26:12.112676+00:00
-- url     : https://prove2.me/theorems/b6978872-9a65-5f43-b27a-a04d8d894322
-- title:
--   Tandem pipeline profiles and finish times
-- statement:
--   Consider a two-stage tandem pipeline processing a sequence of $n$ tiles in order. Stage A processes the tiles first and stage B processes them in the same order, starting each tile only when stage A has finished that tile and stage B has finished the previous tile. Queueing between the stages is unlimited. All durations are nonnegative integers.
--
--   For a stage with per-tile duration cap $c$ and total duration $T$, a timing trace is a function $f$ from natural numbers to natural numbers recording cumulative processing time. The trace is compatible when it starts at $0$, reaches $T$ after $n$ tiles, is nondecreasing, and increases by at most $c$ per tile:
--
--   $$
--   f(0)=0,\quad f(n)=T,\quad f(i)\le f(i+1)\le f(i)+c\ \text{for } i<n.
--   $$
--
--   Given two compatible traces $f$ and $g$, the finish time after $m$ tiles is defined recursively by $F_0=0$ and $F_{m+1}=\max(f(m+1), F_m) + (g(m+1)-g(m))$: tile $m+1$ leaves stage B at the later of its stage-A completion and the previous stage-B completion, plus its stage-B duration. A pair of traces meets a deadline $D$ when $F_n \le D$.
--
--   These definitions isolate exactly the timing data needed to state sharp best-case and worst-case deadline criteria for a tandem pipeline from aggregate stage timings alone, and they can be reused by any statement about cumulative two-stage processing times.
--
--   **Formalization Note** In Lean, compatibility is the predicate `Profile`, the finish time is the recursive function `finish` on natural numbers, and meeting a deadline is the predicate `Meets`, all in the namespace `MindUpload.TandemTotals`.
-- source:
--   https://mind-upload.com/future.html

import Mathlib.Data.Nat.Init

namespace MindUpload.TandemTotals

def Profile (n cap total : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ f n = total ∧
    ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i + cap

def finish (f g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (f (i+1)) (finish f g i) + (g (i+1) - g i)

def Meets (n deadline : ℕ) (f g : ℕ → ℕ) : Prop :=
  finish f g n ≤ deadline

end MindUpload.TandemTotals


