-- Prove2me | Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
-- name    : NudgeCongestion_CNA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:53.018492+00:00
-- url     : https://prove2.me/theorems/c1915520-8412-5dab-8965-5f60d1783947
-- title:
--   Allocations, feasibility, Capacitated Nudge Allocation CNA(C, u) and CNA(C), safety
-- statement:
--   Students form a finite set $S$, programs a finite set $J$. The desirable matches $Z$ and a nudge allocation $X$ are binary student–program matrices, written as the sets of their $1$-entries; an allocation satisfies $X \subseteq Z$. The nudge-eligible programs are $P = \{j : Z_{ij} = 1 \text{ for some } i\}$, $k_i(X) = \sum_j X_{ij}$ is the number of nudges of student $i$, and $X$ is feasible for $Z, C$ when $X \subseteq Z$ and $\sum_i X_{ij} \le C_j$ for every $j \in P$ (a capacity vector $C \in \mathbb N^P$ is a function $J \to \mathbb N$ read only on $P$).
--
--   $X$ is an optimum of $\mathrm{CNA}(C,u)$ if it is feasible and maximizes $\sum_{i} u(k_i(X))$ among feasible allocations. A tie-break is an injective rank on allocations, and $\mathrm{CNA}(C)$ is the optimum of least rank. A CNA utility $u:\mathbb N\to\mathbb R_{\ge 0}$ is (weakly) increasing and strictly discretely concave ($u(t+2)-u(t+1) < u(t+1)-u(t)$); discrete concavity is the weak version. $\bar c_j = \sum_i Z_{ij}$, and $C \le C'$ is compared on $P$. For an oracle $O$ with $O_j(X) \in \{0,1\}$, $X$ is safe if $O_j(X) = 1$ for every $j \in P$, and $C$ is safe if $\mathrm{CNA}(C)$ is safe (Definition 2).
-- source:
--   arXiv:2610.08275v1, Section 3.3.1 and Definition 2, pp. 7, 9-10 (PDF 8, 10-11)

import Mathlib

/-!
# Capacitated Nudge Allocation (Chiang et al. 2026, Section 3.3.1)

Students form a finite type `S`, programs a finite type `J`.  A binary student-program matrix
is encoded by the finite set of its `1` entries: the desirable matches `Z` are a finite set
of pairs `(i, j)`, and a nudge allocation `X` is a set of pairs with `X ⊆ Z` (`X_ij ≤ Z_ij`).
The nudge-eligible programs are `P = {j : Z_ij = 1 for some i}` (`elig Z`).

A nudge-capacity vector `C ∈ ℕ^P` is encoded as `C : J → ℕ`; every definition below reads
`C` only at programs of `P`, so its coordinates outside `P` are inert.
-/

namespace NudgeCongestion

open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

/-- The nudge-eligible programs `P = {j : Z_ij = 1 for some student i}`. -/
def elig (Z : Finset (S × J)) : Finset J := Z.image Prod.snd

/-- The number of nudges sent to program `j`: `∑_{i ∈ S} X_ij`. -/
def load (X : Finset (S × J)) (j : J) : ℕ := (X.filter (fun p => p.2 = j)).card

/-- `k_i(X) = ∑_j X_ij`, the number of nudges student `i` receives. -/
def numNudges (X : Finset (S × J)) (i : S) : ℕ := (X.filter (fun p => p.1 = i)).card

/-- `X` is feasible for `Z, C`: `X_ij ∈ {0,1}`, `X_ij ≤ Z_ij` for all `i, j`, and
`∑_{i ∈ S} X_ij ≤ C_j` for every `j ∈ P`. -/
def IsFeasible (Z : Finset (S × J)) (C : J → ℕ) (X : Finset (S × J)) : Prop :=
  X ⊆ Z ∧ ∀ j ∈ elig Z, load X j ≤ C j

/-- The (finite) set of allocations feasible for `Z, C`. -/
noncomputable def feasibleSet (Z : Finset (S × J)) (C : J → ℕ) : Finset (Finset (S × J)) := by
  classical
  exact Z.powerset.filter (IsFeasible Z C)

/-- The CNA objective `∑_{i ∈ S} u(k_i(X))`. -/
noncomputable def utility (u : ℕ → ℝ) (X : Finset (S × J)) : ℝ :=
  ∑ i : S, u (numNudges X i)

/-- `X` is an optimum of `CNA(C, u)`: feasible for `Z, C` and maximizing `∑_i u(k_i(X))`
among all allocations feasible for `Z, C`. -/
def IsCNAOpt (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) (X : Finset (S × J)) : Prop :=
  IsFeasible Z C X ∧ ∀ Y : Finset (S × J), IsFeasible Z C Y → utility u Y ≤ utility u X

/-- The set of optima of `CNA(C, u)` (as a finite set). -/
noncomputable def cnaSet (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) :
    Finset (Finset (S × J)) := by
  classical
  exact (feasibleSet Z C).filter (IsCNAOpt Z C u)

/-- A fixed ordering over allocations, used to break ties in CNA: allocation `X` precedes `Y`
when `rank X < rank Y`; `rank` is injective, so the ordering is strict and total. -/
structure TieBreak (S J : Type*) where
  rank : Finset (S × J) → ℕ
  rank_injective : Function.Injective rank

/-- `CNA(C)`: the optimum of `CNA(C, u)` that comes first in the fixed ordering `tb`.
(The optimum set is never empty, since `X = ∅` is feasible; the `else` branch is unreachable.) -/
noncomputable def CNA (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) (tb : TieBreak S J) :
    Finset (S × J) := by
  classical
  exact if h : (cnaSet Z C u).Nonempty then
    Classical.choose ((cnaSet Z C u).exists_min_image tb.rank h)
  else ∅

/-- Discrete concavity: the increments `f(t) - f(t-1)` are non-increasing in `t ≥ 1`. -/
def DiscConcave (f : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, f (t + 2) - f (t + 1) ≤ f (t + 1) - f t

/-- Strict discrete concavity: the increments `f(t) - f(t-1)` are strictly decreasing in
`t ≥ 1`. -/
def StrictDiscConcave (f : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, f (t + 2) - f (t + 1) < f (t + 1) - f t

/-- The utilities CNA uses: `u : ℕ → ℝ_{≥0}`, increasing (weakly) and strictly discretely
concave. -/
def IsCNAUtility (u : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ u n) ∧ Monotone u ∧ StrictDiscConcave u

/-- The upper bounds `c̄_j = ∑_i Z_ij` (zero outside `P`). -/
def cbar (Z : Finset (S × J)) (j : J) : ℕ := (Z.filter (fun p => p.2 = j)).card

/-- Coordinatewise order of capacity vectors in `ℕ^P`: `C_j ≤ C'_j` for every `j ∈ P`. -/
def capLE (Z : Finset (S × J)) (C C' : J → ℕ) : Prop :=
  ∀ j ∈ elig Z, C j ≤ C' j

/-- Definition 2: allocation `X` is safe for the oracle `O` if `O_j(X) = 1` for every
`j ∈ P`. -/
def IsSafeAlloc (Z : Finset (S × J)) (O : Finset (S × J) → J → Bool)
    (X : Finset (S × J)) : Prop :=
  ∀ j ∈ elig Z, O X j = true

/-- Definition 2: capacities `C` are safe if the induced allocation `CNA(C)` is safe. -/
def IsSafeCap (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (C : J → ℕ) : Prop :=
  IsSafeAlloc Z O (CNA Z C u tb)

end NudgeCongestion


