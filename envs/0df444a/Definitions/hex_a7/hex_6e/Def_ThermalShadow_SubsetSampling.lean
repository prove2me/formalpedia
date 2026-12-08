-- Prove2me | Definitions.hex_a7.hex_6e.Def_ThermalShadow_SubsetSampling
-- name    : ThermalShadow_SubsetSampling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:35.894382+00:00
-- url     : https://prove2.me/theorems/a76ea5d8-4f5b-5733-8f26-d5b59aa13447
-- title:
--   Rounding $r(p)$ to multiples of $1/K$, balanced bins, sampling a random $K$-subset, and randomized estimators
-- statement:
--   * **Rounding.** $q=r(p)$ for $p\in\Delta_m$ is defined by $q_1+\dots+q_i=\lfloor K(p_1+\dots+p_i)+\tfrac12\rfloor/K$. The integer counts are $Kq_i=\lfloor K\sum_{j\le i}p_j+\tfrac12\rfloor-\lfloor K\sum_{j<i}p_j+\tfrac12\rfloor$.
--   * **Balanced bins.** A map $\mathrm{bin}:\{0,1\}^n\to[m]$ partitions $\{0,1\}^n$ into bins $B_i$ whose sizes differ by at most $1$.
--   * **Subset sampling.** Given counts $c_i$ ($c_i=Kq_i$), $I$ is uniformly random among the $K$-subsets of $\{0,1\}^n$ with $|I\cap B_i|=c_i$. A transcript of $S$ i.i.d. uniform samples from the elements of $I$ has probability $\mathbb E_I\prod_s\mathbf 1[y_s\in I]/K$.
--   * **I.i.d. sampling** from $p$: transcript $x$ has probability $\prod_sp_{x_s}$.
--   * **Randomized algorithm.** An algorithm with $S$ samples maps each transcript to a probability distribution on its output space: the law of its output, its coins included. Its success probability for a success set $G$ is $\sum_x\Pr[x]\cdot\Pr[\text{output}\in G\mid x]$.
--
--   **Formalization Note** Bins are indexed $0,\dots,m-1$. Probability vectors are elements of Mathlib's standard simplex.
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Appendix B.2, pp. 19–21

import Mathlib
import Definitions.hex_d2.hex_ea.Def_ThermalShadow_Basic

/-!
# Rounding to multiples of `1/K`, balanced bins, sampling from a random `K`-subset, and randomized
estimation algorithms

Chen, Gilyén, arXiv:2603.16845v2, Appendix B.2 (pp. 19–21), Lemma 6 and Corollary 3.

* The **rounding** `q = r(p)` of `p ∈ Δ_m` to multiples of `1/K`:
  `q_1 + ⋯ + q_i = ⌊K(p_1 + ⋯ + p_i) + ½⌋ / K`. The integer counts are
  `roundCount K p i = K q_i = ⌊K ∑_{j ≤ i} p_j + ½⌋ − ⌊K ∑_{j < i} p_j + ½⌋`, and
  `roundDist K p = roundCount K p / K`.
* **Balanced bins.** `bin : {0,1}^n → Fin m` partitions `{0,1}^n` into `m` bins whose sizes differ
  by at most `1`.
* **Subset sampling.** Given counts `cnt : Fin m → ℕ` (`cnt_i = K q_i`), `I` is uniformly random
  among the `K`-subsets of `{0,1}^n` with `|I ∩ B_i| = cnt_i` (`validSubsets`). The algorithm sees
  `S` i.i.d. uniform elements of `I`. The probability of the transcript `y` is
  `subsetProb K bin cnt y = avg_I ∏_s 1[y_s ∈ I]/K`.
* **I.i.d. sampling** from `p ∈ Δ_m`: transcript `x ∈ (Fin m)^S` with probability `∏_s p(x_s)`.
* A **randomized algorithm** with `S` samples from the alphabet `X` and outputs in `V` is a map
  `alg : X^S → Measure V` into probability measures: the law of its output given the samples, its
  internal coins included. `algSuccess prob alg G = ∑_x prob(x) · alg(x)(G)` is the probability
  that the output lies in the success set `G`.
-/

namespace ThermalShadow

/-- The integer counts `K q_i` of the rounding `q = r(p)` (p. 19):
`⌊K ∑_{j ≤ i} p_j + ½⌋ − ⌊K ∑_{j < i} p_j + ½⌋`. -/
noncomputable def roundCount {m : ℕ} (K : ℕ) (p : Fin m → ℝ) (i : Fin m) : ℤ :=
  ⌊(K : ℝ) * (∑ j ∈ Finset.univ.filter (fun j => j ≤ i), p j) + 1 / 2⌋ -
    ⌊(K : ℝ) * (∑ j ∈ Finset.univ.filter (fun j => j < i), p j) + 1 / 2⌋

/-- The rounding `r(p)` of `p ∈ Δ_m` to multiples of `1/K` (p. 19). -/
noncomputable def roundDist {m : ℕ} (K : ℕ) (p : Fin m → ℝ) (i : Fin m) : ℝ :=
  (roundCount K p i : ℝ) / K

/-- A partition of `{0,1}^n` into `m` bins `B_i = bin⁻¹(i)` whose sizes differ by at most `1`. -/
def IsBalancedBins {n m : ℕ} (bin : (Fin n → Bool) → Fin m) : Prop :=
  ∀ i j : Fin m, ((Finset.univ.filter fun b => bin b = i).card : ℤ) ≤
    ((Finset.univ.filter fun b => bin b = j).card : ℤ) + 1

/-- The `K`-subsets `I ⊆ {0,1}^n` with `|I ∩ B_i| = cnt_i` for every bin `i`. -/
def validSubsets {n m : ℕ} (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ) :
    Finset (Finset (Fin n → Bool)) :=
  Finset.univ.filter fun I => I.card = K ∧ ∀ i, (I.filter fun b => bin b = i).card = cnt i

open Classical in
/-- The probability of the transcript `y` of `S` i.i.d. uniform samples from the elements of `I`,
where `I` is uniformly random among `validSubsets K bin cnt`:
`(1/#valid) ∑_I ∏_s 1[y_s ∈ I] / K`. -/
noncomputable def subsetProb {n m S : ℕ} (K : ℕ) (bin : (Fin n → Bool) → Fin m)
    (cnt : Fin m → ℕ) (y : Fin S → (Fin n → Bool)) : ℝ :=
  ((validSubsets K bin cnt).card : ℝ)⁻¹ *
    ∑ I ∈ validSubsets K bin cnt, ∏ s, (if y s ∈ I then (1 : ℝ) / K else 0)

/-- The probability `∏_s p(x_s)` of the transcript `x` of `S` i.i.d. samples from `p`. -/
def iidProb {m S : ℕ} (p : Fin m → ℝ) (x : Fin S → Fin m) : ℝ := ∏ s, p (x s)

/-- The success probability `∑_x prob(x) · alg(x)(G)` of a randomized algorithm with sample
transcript law `prob` and success set `G`. -/
noncomputable def algSuccess {X V : Type*} [Fintype X] [MeasurableSpace V] {S : ℕ}
    (prob : (Fin S → X) → ℝ) (alg : (Fin S → X) → MeasureTheory.Measure V) (G : Set V) : ℝ :=
  ∑ x, prob x * (alg x G).toReal

end ThermalShadow


