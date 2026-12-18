-- Prove2me | Definitions.hex_fe.hex_b6.Def_NudgeCongestion_NudgeCapComputation
-- name    : NudgeCongestion_NudgeCapComputation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:57.066789+00:00
-- url     : https://prove2.me/theorems/feb65a53-f9ae-570d-bf4f-e26da8e39ba7
-- title:
--   Assumption 2 and Algorithm 1 (NudgeCapComputation) with its oracle-call count
-- statement:
--   Assumption 2 for an oracle $O$: $O_j(\emptyset) = 1$ for $j \in P$; and for every capacity vector $C$, $j \in P$ and $c \le c'$: $O_j(\mathrm{CNA}(C_{-j}, c')) = 1$ implies $O_j(\mathrm{CNA}(C_{-j}, c)) = 1$, and $O_k(\mathrm{CNA}(C_{-j}, c)) = 1$ implies $O_k(\mathrm{CNA}(C_{-j}, c')) = 1$ for every $k \in P$, $k \ne j$.
--
--   Algorithm 1 from upper bounds $\bar c$: $C^{(0)} = \bar c$; in round $t$, every $j \in P$ is updated from $C^{(t-1)}$ by a binary search on $[0, C^{(t-1)}_j]$ for the largest $c$ with $O_j(\mathrm{CNA}(C^{(t-1)}_{-j}, c)) = 1$ (keep $lo = 0$, $hi = C^{(t-1)}_j$; while $lo < hi$ query $mid = \lfloor (lo+hi+1)/2 \rfloor$ and set $lo = mid$ on a $1$, else $hi = mid - 1$; each query is one oracle call). The algorithm returns $C^{(T)}$ at the first round $T \ge 1$ with $C^{(T)} = C^{(T-1)}$; `oracleCalls` counts the queries of rounds $1, \dots, T$.
-- source:
--   arXiv:2610.08275v1, Section 3.3.2, Assumption 2 and Algorithm 1, pp. 8, 10 (PDF 9, 11)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA

/-!
# Assumption 2 and NudgeCapComputation (Chiang et al. 2026, Section 3.3.2, Algorithm 1)

`CNA(C)` is `CNA Z C u tb` for a fixed utility `u` and tie-break `tb`; a constraint oracle is
`O : allocations → programs → Bool` (`O_j(X) ∈ {0, 1}`).  `(C_{-j}, c)` is
`Function.update C j c`.

**Binary-search cost model.**  For program `j` the update searches `[0, C^{(t-1)}_j]` with the
predicate `c ↦ O_j(CNA(C^{(t-1)}_{-j}, c))`: keep `lo = 0`, `hi = C^{(t-1)}_j`; while `lo < hi`,
query the upper midpoint `mid = ⌊(lo + hi + 1)/2⌋` (one oracle call), and set `lo := mid` if the
answer is `1`, else `hi := mid - 1`; return `lo`.  The value `0` is never queried.  Every
oracle evaluation is counted.
-/

namespace NudgeCongestion

open Finset

/-- Binary search for the largest `c ∈ [lo, hi]` with `p c = true`, as described above.
Returns `(result, number of queries of p)`. -/
def binarySearch (p : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if h : lo < hi then
    if p ((lo + hi + 1) / 2) then
      ((binarySearch p ((lo + hi + 1) / 2) hi).1,
        (binarySearch p ((lo + hi + 1) / 2) hi).2 + 1)
    else
      ((binarySearch p lo ((lo + hi + 1) / 2 - 1)).1,
        (binarySearch p lo ((lo + hi + 1) / 2 - 1)).2 + 1)
  else (lo, 0)
termination_by hi - lo
decreasing_by all_goals omega

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

/-- Assumption 2 (feasible and monotone congestion constraint) for the oracle `O`, with
`CNA(C) = CNA Z C u tb`: `O_j(0) = 1`; and holding `C_{-j}` fixed, `O_j(CNA(C_{-j}, c))` is
non-increasing in `c` while `O_k(CNA(C_{-j}, c))` is non-decreasing in `c` for every `k ≠ j`
(programs `j, k ∈ P`, every capacity vector `C`). -/
def Assumption2 (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) : Prop :=
  (∀ j ∈ elig Z, O ∅ j = true) ∧
  ∀ C : J → ℕ, ∀ j ∈ elig Z, ∀ c c' : ℕ, c ≤ c' →
    (O (CNA Z (Function.update C j c') u tb) j = true →
      O (CNA Z (Function.update C j c) u tb) j = true) ∧
    (∀ k ∈ elig Z, k ≠ j →
      O (CNA Z (Function.update C j c) u tb) k = true →
      O (CNA Z (Function.update C j c') u tb) k = true)

/-- The binary search of program `j`'s update from the capacity vector `C`. -/
noncomputable def capSearch (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (C : J → ℕ) (j : J) : ℕ × ℕ :=
  binarySearch (fun c => O (CNA Z (Function.update C j c) u tb) j) 0 (C j)

/-- One round of Algorithm 1: every program `j ∈ P` is updated from the same `C^{(t-1)}`
(`C^{(t)}_j ←` the binary-search value); coordinates outside `P` are copied. -/
noncomputable def capRound (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (C : J → ℕ) : J → ℕ := fun j =>
  if j ∈ elig Z then (capSearch Z u tb O C j).1 else C j

/-- Oracle calls made by one round from `C`. -/
noncomputable def roundCalls (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (C : J → ℕ) : ℕ :=
  ∑ j ∈ elig Z, (capSearch Z u tb O C j).2

/-- The iterates `C^{(t)}` of NudgeCapComputation(O, ub): `C^{(0)} = ub`,
`C^{(t)} = capRound C^{(t-1)}`. -/
noncomputable def capIter (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (ub : J → ℕ) : ℕ → (J → ℕ)
  | 0 => ub
  | t + 1 => capRound Z u tb O (capIter Z u tb O ub t)

/-- `T` is the round at which NudgeCapComputation(O, ub) returns: the first `T ≥ 1` with
`C^{(T)} = C^{(T-1)}`.  The algorithm returns `C^{(T)}`. -/
def IsStopRound (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (ub : J → ℕ) (T : ℕ) : Prop :=
  1 ≤ T ∧ capIter Z u tb O ub T = capIter Z u tb O ub (T - 1) ∧
  ∀ t, 1 ≤ t → t < T → capIter Z u tb O ub t ≠ capIter Z u tb O ub (t - 1)

/-- Total oracle calls of rounds `1, …, T`. -/
noncomputable def oracleCalls (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (ub : J → ℕ) (T : ℕ) : ℕ :=
  ∑ t ∈ range T, roundCalls Z u tb O (capIter Z u tb O ub t)

end NudgeCongestion


