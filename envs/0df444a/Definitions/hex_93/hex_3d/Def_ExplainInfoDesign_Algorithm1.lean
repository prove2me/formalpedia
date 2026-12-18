-- Prove2me | Definitions.hex_93.hex_3d.Def_ExplainInfoDesign_Algorithm1
-- name    : ExplainInfoDesign_Algorithm1
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:25:46.771185+00:00
-- url     : https://prove2.me/theorems/933d3038-3217-5ca3-b51c-4d9bcdde08c1
-- title:
--   Algorithm 1: converting a bi-pooling policy into an interval-partitional policy
-- statement:
--   **Algorithm 1** (p. 25). Input: a bi-pooling policy $\pi^*$ with intervals $(b_{i-1},b_i)$. An interval where $\pi^*$ sends one signal is kept. In an interval where $\pi^*$ sends two signals with posterior means $\mu_{i,1}<\mu_{i,2}$ and conditional probabilities $p_{i,1},p_{i,2}$: if $p_{i,1}u(\mu_{i,1})\ge p_{i,2}u(\mu_{i,2})$ choose $c_i\in(b_{i-1},b_i)$ with $\mathbb E_F[\theta\mid(b_{i-1},c_i)]=\mu_{i,1}$, otherwise with $\mathbb E_F[\theta\mid(c_i,b_i)]=\mu_{i,2}$, and split the interval into $(b_{i-1},c_i)$ and $(c_i,b_i)$. The output $\pi_A$ sends one signal on each resulting interval.
--
--   Formally: `condMean F a b` $=\int_{(a,b)}\theta\,dF/F((a,b))$; `IsAlg1Cutoffs` states lines 7-10 for every two-signal interval; `alg1CutSet` is $\{b_i\}\cup\{c_i: \text{two-signal } i\}$; `IsPartitionalWith C K π` says $\pi$ is $\pi_A$ for cut points $0=a_0\le\dots\le a_K=1$ whose set of values is exactly $C$; `IsAlg1Output` combines the two.
--
--   **Formalization Note.** The conditional probabilities $p_{i,k}$ are the unconditional ones divided by the same positive number, so line 7 compares unconditional probabilities. An interval "sends two signals" when it carries two signals of positive probability with distinct posterior means; two signals with equal means act as a single signal (same utility) and the interval is kept.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Algorithm 1, p. 25 (PDF 26)

import Mathlib
import Definitions.hex_62.hex_88.Def_ExplainInfoDesign_BiPooling

open MeasureTheory Set

namespace ExplainInfoDesign

/-- The conditional mean `E_{θ∼F}[θ | (a, b)] = ∫_a^b θ dF(θ) / ∫_a^b dF(θ)` (Algorithm 1,
lines 8 and 10, p. 25). -/
noncomputable def condMean (F : Measure ℝ) (a b : ℝ) : ℝ :=
  (∫ θ in Ioo a b, θ ∂F) / F.real (Ioo a b)

/-- In the bi-pooling interval `i` the policy sends two signals `s₁ ≠ s₂` (both of positive
probability) with posterior means `μ_{i,1} < μ_{i,2}` (Algorithm 1, lines 4-5, p. 25). -/
def IsTwoSignalPair (F : Measure ℝ) {K n : ℕ} (π : Scheme ℝ K) (part : Fin K → Fin n)
    (i : Fin n) (s₁ s₂ : Fin K) : Prop :=
  part s₁ = i ∧ part s₂ = i ∧ 0 < sigProb F π s₁ ∧ 0 < sigProb F π s₂ ∧
    postMean F π s₁ < postMean F π s₂

/-- The cutoffs `c_i` of Algorithm 1 (lines 7-10, p. 25) for the bi-pooling policy `π` with
interval structure `(n, b, part)`: in every interval `(b_i, b_{i+1})` where `π` sends two signals
with means `μ_{i,1} < μ_{i,2}` and probabilities `p_{i,1}, p_{i,2}`, `c_i ∈ (b_i, b_{i+1})` and
* if `p_{i,1} u(μ_{i,1}) ≥ p_{i,2} u(μ_{i,2})` then `E_F[θ | (b_i, c_i)] = μ_{i,1}`;
* otherwise `E_F[θ | (c_i, b_{i+1})] = μ_{i,2}`.

**Formalization Note.** `p_{i,k}` are the conditional probabilities given the interval; they are
the unconditional probabilities divided by the same positive number, so the comparison is made
with unconditional probabilities. Intervals with at most one signal of positive probability, or
two signals with the same posterior mean (which act as one signal), impose no condition. -/
def IsAlg1Cutoffs (F : Measure ℝ) (u : ℝ → ℝ) {K n : ℕ} (π : Scheme ℝ K) (b : ℕ → ℝ)
    (part : Fin K → Fin n) (c : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (s₁ s₂ : Fin K), IsTwoSignalPair F π part i s₁ s₂ →
    c i ∈ Ioo (b i) (b (i + 1)) ∧
    (sigProb F π s₂ * u (postMean F π s₂) ≤ sigProb F π s₁ * u (postMean F π s₁) →
      condMean F (b i) (c i) = postMean F π s₁) ∧
    (sigProb F π s₁ * u (postMean F π s₁) < sigProb F π s₂ * u (postMean F π s₂) →
      condMean F (c i) (b (i + 1)) = postMean F π s₂)

/-- The cut points of the output of Algorithm 1 (line 11, p. 25): all `b_i` together with the
cutoff `c_i` of every interval in which `π` sends two signals. -/
def alg1CutSet (F : Measure ℝ) {K n : ℕ} (π : Scheme ℝ K) (b : ℕ → ℝ) (part : Fin K → Fin n)
    (c : Fin n → ℝ) : Set ℝ :=
  {y | ∃ i : ℕ, i ≤ n ∧ y = b i} ∪
    {y | ∃ i : Fin n, (∃ s₁ s₂, IsTwoSignalPair F π part i s₁ s₂) ∧ y = c i}

/-- `π` is the interval-partitional policy `π_A` whose cut points are exactly the set `C`
(`C` together with `0, 1`, listed in increasing order, possibly with repetitions): there are
`0 = a_0 ≤ a_1 ≤ ⋯ ≤ a_K = 1` with `{a_0, …, a_K} = C` and `π` sends one signal, signal `i`, on
each interval `(a_i, a_{i+1})`. This is how Algorithm 1 "lets π_A send one signal for each of the
intervals" (lines 3 and 11, p. 25). -/
def IsPartitionalWith (C : Set ℝ) (K : ℕ) (π : Scheme ℝ K) : Prop :=
  ∃ a : ℕ → ℝ, a 0 = 0 ∧ a K = 1 ∧ (∀ i < K, a i ≤ a (i + 1)) ∧ (∀ i ≤ K, a i ∈ C) ∧
    (∀ y ∈ C, ∃ i ≤ K, a i = y) ∧ ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1

/-- `πA` is an output of Algorithm 1 (p. 25) on the bi-pooling policy `π` with interval
structure `(n, b, part)`: the cutoffs `c` satisfy lines 7-10 and `πA` is the partitional policy
with cut points `{b_i} ∪ {c_i}` (one signal per resulting interval). -/
def IsAlg1Output (F : Measure ℝ) (u : ℝ → ℝ) {K n : ℕ} (π : Scheme ℝ K) (b : ℕ → ℝ)
    (part : Fin K → Fin n) (c : Fin n → ℝ) (πA : Scheme ℝ K) : Prop :=
  IsAlg1Cutoffs F u π b part c ∧ IsPartitionalWith (alg1CutSet F π b part c) K πA

end ExplainInfoDesign


