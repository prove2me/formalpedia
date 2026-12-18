-- Prove2me | Definitions.hex_be.hex_c3.Def_NudgeCongestion_Cov
-- name    : NudgeCongestion_Cov
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:29.50219+00:00
-- url     : https://prove2.me/theorems/bec3f811-0dd7-5450-b64b-ff4bc6c4ec0c
-- title:
--   Coverage Cov_k, prefix-maximal and lexicographic maximum coverage, Cov_max(Z, C), problems (3)-(4)
-- statement:
--   Definition 7: $\mathrm{Cov}_k(X) = \#\{i : k_i(X) \ge k\}$, and $\mathrm{Cov}(X) = \mathrm{Cov}_1(X)$. Definition 8: $X^*$ has lexicographic maximum coverage (given $Z, C$) if no feasible $X$ and $k$ have $\mathrm{Cov}_k(X) > \mathrm{Cov}_k(X^*)$ and $\mathrm{Cov}_{k'}(X) = \mathrm{Cov}_{k'}(X^*)$ for all $k' < k$. Definition 9: $X^*$ has prefix-maximal coverage if $\sum_{r=1}^k \mathrm{Cov}_r(X^*) \ge \sum_{r=1}^k \mathrm{Cov}_r(X)$ for every feasible $X$ and every $k \ge 1$. Definition 10: with $B = \sum_{j \in P} C_j$ and $N(X) = \sum_{i,j} X_{ij}$, the predicate `IsCovMax Z C m` says $m$ is the maximum of $\{\mathrm{Cov}(X) : X \text{ feasible}, N(X) = B\}$ (attained, and an upper bound). `IsLinearOpt` is an optimizer of problem (3), $\max \sum_i k_i(X)$ over feasible $X$. `maxEligible Z` is $K = \max_i \sum_j Z_{ij}$.
-- source:
--   arXiv:2610.08275v1, Appendix B, Definitions 7-10, pp. 30-31, 35 (PDF 31-32, 36)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA

/-!
# Coverage (Chiang et al. 2026, Appendix B, Definitions 7-10)
-/

namespace NudgeCongestion

open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

/-- Definition 7: `Cov_k(X) = ∑_{i ∈ S} 1{k_i(X) ≥ k}`. -/
def Cov (k : ℕ) (X : Finset (S × J)) : ℕ :=
  (univ.filter (fun i : S => k ≤ numNudges X i)).card

/-- `Cov(X) = Cov_1(X)`, the number of students with at least one nudge. -/
def coverage (X : Finset (S × J)) : ℕ := Cov 1 X

/-- Definition 8: `Xs` has lexicographic maximum coverage among the allocations feasible for
`Z, C`: no feasible `X` and `k` have `Cov_k(X) > Cov_k(Xs)` and `Cov_k'(X) = Cov_k'(Xs)` for
all `k' < k`. -/
def LexMaxCoverage (Z : Finset (S × J)) (C : J → ℕ) (Xs : Finset (S × J)) : Prop :=
  ¬ ∃ X : Finset (S × J), IsFeasible Z C X ∧
    ∃ k : ℕ, Cov k Xs < Cov k X ∧ ∀ k' < k, Cov k' X = Cov k' Xs

/-- Definition 9: `Xs` has prefix-maximal coverage among the allocations feasible for `Z, C`:
for every feasible `X` and every `k ≥ 1`, `∑_{r=1}^k Cov_r(Xs) ≥ ∑_{r=1}^k Cov_r(X)`. -/
def PrefixMaximal (Z : Finset (S × J)) (C : J → ℕ) (Xs : Finset (S × J)) : Prop :=
  ∀ X : Finset (S × J), IsFeasible Z C X → ∀ k : ℕ, 1 ≤ k →
    ∑ r ∈ Icc 1 k, Cov r X ≤ ∑ r ∈ Icc 1 k, Cov r Xs

/-- `B = ∑_{j ∈ P} C_j`, the total nudge capacity. -/
def capSum (Z : Finset (S × J)) (C : J → ℕ) : ℕ := ∑ j ∈ elig Z, C j

/-- Definition 10: `m = Cov_max(Z, C) = max {Cov(X) : X satisfies (2), N(X) = B}`, stated as
"`m` is the maximum of this set": the value `m` is attained by some full-utilization feasible
allocation and bounds the coverage of every one.  (`N(X) = ∑_{i,j} X_ij = |X|`.) -/
def IsCovMax (Z : Finset (S × J)) (C : J → ℕ) (m : ℕ) : Prop :=
  (∃ X : Finset (S × J), IsFeasible Z C X ∧ X.card = capSum Z C ∧ coverage X = m) ∧
  ∀ X : Finset (S × J), IsFeasible Z C X → X.card = capSum Z C → coverage X ≤ m

/-- `X` is an optimizer of the linear problem (3): maximize `∑_i k_i(X)` subject to (2). -/
def IsLinearOpt (Z : Finset (S × J)) (C : J → ℕ) (X : Finset (S × J)) : Prop :=
  IsFeasible Z C X ∧ ∀ Y : Finset (S × J), IsFeasible Z C Y →
    ∑ i : S, numNudges Y i ≤ ∑ i : S, numNudges X i

/-- `K = max_i K_i` with `K_i = ∑_j Z_ij`, the largest number of nudges a student can get. -/
def maxEligible (Z : Finset (S × J)) : ℕ :=
  univ.sup (fun i : S => (Z.filter (fun p => p.1 = i)).card)

end NudgeCongestion


