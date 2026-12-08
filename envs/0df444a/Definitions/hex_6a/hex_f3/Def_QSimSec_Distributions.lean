-- Prove2me | Definitions.hex_6a.hex_f3.Def_QSimSec_Distributions
-- name    : QSimSec_Distributions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:41.669971+00:00
-- url     : https://prove2.me/theorems/6af39cc6-b8c7-5c9d-b04c-2dbc93832ad5
-- title:
--   Distributions on finite-or-infinite sequences, statistical distance, small functions and indistinguishability
-- statement:
--   **Distributions of traces.** A probability distribution on finite or infinite sequences over an alphabet $A$ is given by its prefix probabilities $\mu(t)=\Pr[\text{the sequence begins with }t]$ (`SeqDist A`); `IsSeqDist` says $\mu([])=1$ and $\sum_a\mu(t\,a)\le\mu(t)$. The point masses are $\Pr[=u]=\mu(u)-\sum_a\mu(u\,a)$ for a finite $u$ (`massFin`) and $\Pr[=\omega]=\inf_n\mu(\omega_0\dots\omega_{n-1})$ for an infinite $\omega$ (`massInf`). The distribution is **discrete** if the point masses sum to $1$. `SeqDist.map f` is the image under the element-wise map that deletes the elements $f$ sends to `none` and replaces the others: for $u\ne[]$ it is $\sum\mu(t)$ over the finite $t$ with $\mathrm{filterMap}\,f\,t=u$ whose last element survives.
--
--   **Definition 10.** $\mathrm{NEGL}$ is the set of $s:\mathbb N\to\mathbb R_{\ge0}$ such that for every polynomial $Q$ positive on $\mathbb N$ there is $k_0$ with $s(k)<1/Q(k)$ for all $k>k_0$. A set $\mathrm{SMALL}$ of functions $\mathbb N\to\mathbb R_{\ge0}$ is a **class of small functions** if it is closed under addition and contains every $g'\le g$ for $g\in\mathrm{SMALL}$. Here $\mathbb N=\{1,2,\dots\}$.
--
--   **Definition 11.** Families $(\mathrm{var}_k)$, $(\mathrm{var}'_k)$ are **perfectly indistinguishable** if $\mathrm{var}_k=\mathrm{var}'_k$ for all $k$, and **statistically indistinguishable** for $\mathrm{SMALL}$ if all of them are discrete and
--   $$k\mapsto\mathrm{StatDist}(\mathrm{var}_k,\mathrm{var}'_k)=\tfrac12\sum_d\big|\Pr(\mathrm{var}_k=d)-\Pr(\mathrm{var}'_k=d)\big|\in\mathrm{SMALL},$$
--   the sum over all finite and all infinite sequences $d$.
--
--   **Formalization Note** The prefix probabilities determine the distribution (cylinder sets form a generating $\pi$-system) and every consistent family comes from a distribution; equal prefix functions mean equal distributions. Sums and the distance are computed in $[0,\infty]$; under discreteness the distance is at most $1$, so its conversion to $\mathbb R_{\ge0}$ loses nothing. "Discrete" is read as countable support.
-- source:
--   D. Unruh, Simulatable Security for Quantum Protocols, arXiv:quant-ph/0409125v2, Definition 6 (pp. 29-30), Definitions 10, 11 (p. 34), Definition 12 (pp. 34-35)

import Mathlib

open scoped ENNReal NNReal

noncomputable section

namespace QSimSec

open Classical

/-!
# Distributions on finite-or-infinite sequences; small functions and indistinguishability

D. Unruh, *Simulatable Security for Quantum Protocols*, arXiv:quant-ph/0409125v2, Definition 6
(the run as a distribution on the trace, pp. 29-30), Definition 12 (views, pp. 34-35),
Definitions 10 and 11 (p. 34).

**Distributions on traces.** A trace is a finite or an infinite sequence over an alphabet `A`. A
probability distribution on such sequences is represented by its *prefix probabilities*
`μ t = Pr[the sequence begins with t]` for finite lists `t` (`SeqDist A`); `IsSeqDist` is the
consistency condition (`μ [] = 1`, `Σ_a μ (t ++ [a]) ≤ μ t`). The prefix probabilities determine the
distribution (the cylinder sets form a generating π-system), and every consistent family arises from
a unique distribution. The point masses are
* `massFin μ u = μ u − Σ_a μ (u ++ [a])` for a finite sequence `u` (the sequence is exactly `u`),
* `massInf μ ω = inf_n μ (ω₀ … ω_{n−1})` for an infinite sequence `ω`.

`SeqDist.map f μ` is the image distribution under the element-wise map `filterMap f` (drop the
elements sent to `none`, replace the others): the image begins with `u ≠ []` iff the sequence has a
prefix `t` whose last element survives and with `filterMap f t = u`; such prefixes are pairwise
incomparable, so the probabilities add.

**Definition 10.** `NEGL`; a class of small functions (`IsSmallClass`). Security parameters range
over `ℕ = {1, 2, …}` (`ℕ+`).

**Definition 11.** Perfect indistinguishability `∀ k, var_k = var'_k`; statistical
indistinguishability for a class `SMALL`: the distributions are discrete and
`k ↦ ½ Σ_d |Pr(var_k = d) − Pr(var'_k = d)|` is in `SMALL`, the sum running over the common domain
of finite and infinite sequences.
-/

/-- A distribution on finite-or-infinite sequences over `A`, given by its prefix probabilities
`μ t = Pr[the sequence begins with t]`. -/
abbrev SeqDist (A : Type*) := List A → ℝ≥0∞

variable {A B : Type*}

/-- Consistency of prefix probabilities: the empty prefix has probability `1`, and the one-letter
extensions of a prefix carry at most its probability. -/
def IsSeqDist (μ : SeqDist A) : Prop :=
  μ [] = 1 ∧ ∀ t : List A, ∑' a, μ (t ++ [a]) ≤ μ t

/-- The image of a sequence distribution under the element-wise map `filterMap f`. -/
def SeqDist.map (f : A → Option B) (μ : SeqDist A) : SeqDist B := fun u =>
  if u = [] then 1 else
    ∑' t : List A, if t.filterMap f = u ∧ (t.getLast?.bind f).isSome then μ t else 0

/-- `Pr[the sequence is exactly the finite sequence u]`. -/
def massFin (μ : SeqDist A) (u : List A) : ℝ≥0∞ := μ u - ∑' a, μ (u ++ [a])

/-- `Pr[the sequence is exactly the infinite sequence ω]`. -/
def massInf (μ : SeqDist A) (ω : ℕ → A) : ℝ≥0∞ := ⨅ n : ℕ, μ (List.ofFn (fun i : Fin n => ω i))

/-- The distribution is discrete: its point masses (finite and infinite sequences) sum to `1`. -/
def IsDiscrete (μ : SeqDist A) : Prop :=
  (∑' u : List A, massFin μ u) + (∑' ω : ℕ → A, massInf μ ω) = 1

/-- `|a − b|` on `[0, ∞]` (for finite arguments). -/
def absDiff (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) + (b - a)

/-- Definition 11: the statistical distance `½ Σ_d |Pr(var = d) − Pr(var' = d)|`, the sum over all
finite and all infinite sequences `d`. -/
def statDist (μ ν : SeqDist A) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ((∑' u : List A, absDiff (massFin μ u) (massFin ν u)) +
    (∑' ω : ℕ → A, absDiff (massInf μ ω) (massInf ν ω)))

/-- Definition 10: the negligible functions `s : ℕ → ℝ≥0`: for every polynomial `Q` that is
positive on `ℕ` there is `k₀` with `s k < 1 / Q(k)` for all `k > k₀`. -/
def NEGL : Set (ℕ+ → ℝ≥0) :=
  {s | ∀ Q : Polynomial ℝ, (∀ k : ℕ+, 0 < Q.eval ((k : ℕ) : ℝ)) →
    ∃ k₀ : ℕ, ∀ k : ℕ+, k₀ < (k : ℕ) → ((s k : ℝ≥0) : ℝ) < 1 / Q.eval ((k : ℕ) : ℝ)}

/-- Definition 10: `SMALL` is a class of small functions: closed under addition, and with `g` it
contains every `g' ≤ g`. -/
def IsSmallClass (SMALL : Set (ℕ+ → ℝ≥0)) : Prop :=
  (∀ f ∈ SMALL, ∀ g ∈ SMALL, f + g ∈ SMALL) ∧ (∀ g ∈ SMALL, ∀ g' : ℕ+ → ℝ≥0, g' ≤ g → g' ∈ SMALL)

/-- Definition 11: perfect indistinguishability `∀ k ∈ ℕ, var_k = var'_k`. -/
def PerfIndist (μ ν : ℕ+ → SeqDist A) : Prop := ∀ k, μ k = ν k

/-- Definition 11: statistical indistinguishability `≈_SMALL`: all distributions are discrete and
the statistical distance, as a function of `k`, lies in `SMALL`. -/
def StatIndist (SMALL : Set (ℕ+ → ℝ≥0)) (μ ν : ℕ+ → SeqDist A) : Prop :=
  (∀ k, IsDiscrete (μ k) ∧ IsDiscrete (ν k)) ∧
    (fun k => (statDist (μ k) (ν k)).toNNReal) ∈ SMALL

end QSimSec


