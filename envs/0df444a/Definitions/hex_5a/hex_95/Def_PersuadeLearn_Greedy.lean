-- Prove2me | Definitions.hex_5a.hex_95.Def_PersuadeLearn_Greedy
-- name    : PersuadeLearn_Greedy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:45.736503+00:00
-- url     : https://prove2.me/theorems/5a95c9fa-a532-56ec-83f3-ff987e379395
-- title:
--   Greedy measure, $g(\mu)$ and the greedy policy (§2.5.1, Definition 2)
-- statement:
--   The greedy measure of a positive finite $\mu$ is the top quantile of $\mu$ with conditional mean $l$: a feasible $\nu\le\mu$ ($\int x\,d\nu\ge l|\nu|$) of maximal mass with $\nu=\mu$ on $(y,1]$ and $\nu=0$ on $[0,y)$ for some $y$ (it is $\mu$ itself if $\bar\mu\ge l$, and $0$ if $\mu$ has no mass at or above $l$). $g(\mu)$ is the maximal mass of a feasible sub-measure, i.e. the mass of the greedy measure. The greedy policy stops in every period according to the greedy measure of the remaining mass $\mu_t$.
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 2.5.1 and Definition 2, p. 12; Section 4.4, p. 26 (PDF 12, 26)

import Mathlib
import Definitions.hex_f5.hex_c2.Def_PersuadeLearn_Stopping

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- The greedy measure of a positive finite measure `μ` (arXiv:2407.13964v1, Section 2.5.1,
p. 12, and Definition 2 (PDF 12)): the top quantile of `μ` whose conditional mean is `l`,
i.e. the measure eliminated by the stopping rule that stops on `(y, 1]`, not on `[0, y)`, and
with the probability at `y` that makes the conditional mean `l`; it maximizes the stopping
probability among all sub-measures satisfying the incentive constraint.

**Formalization Note.** The predicate states both properties the paper attributes to it:
`ν ≤ μ` is feasible (`∫ x dν ≥ l |ν|`), has maximal mass among feasible `ν' ≤ μ`, and has the
top-quantile shape (`ν = μ` on `(y, 1]` and `ν = 0` on `[0, y)` for some `y`). This covers the
paper's edge cases: if `μ̄ ≥ l` the greedy measure is `μ` itself, and if `μ` has no mass at or
above `l` it is `0`. The greedy measure exists and is unique for every finite `μ`. -/
def IsGreedyMeasure (l : ℝ) (μ ν : Measure Belief) : Prop :=
  ν ≤ μ ∧ IsIC l ν ∧ (∀ ν' : Measure Belief, ν' ≤ μ → IsIC l ν' → mass ν' ≤ mass ν) ∧
    ∃ y : ℝ, ν.restrict {x : Belief | y < (x : ℝ)} = μ.restrict {x : Belief | y < (x : ℝ)} ∧
      ν {x : Belief | (x : ℝ) < y} = 0

/-- `g(μ)`, the persuasion probability (mass) of the greedy policy for `μ`
(arXiv:2407.13964v1, Section 4.4, p. 26 (PDF 26): "let `ν` be the greedy policy with respect to
`μ`, and set `g(μ) := |ν|`").

**Formalization Note.** Defined as the maximal mass of a feasible sub-measure,
`sup {|ν| : ν ≤ μ, ∫ x dν ≥ l |ν|}`, which is the mass of the greedy measure (Section 2.5.1,
p. 12: the greedy rule "maximizes the probability `P(τ = 1)` across all stopping rules" with
`E[X_1 | τ = 1] ≥ l`). For finite `μ` the set is nonempty and bounded by `|μ|`. -/
noncomputable def greedyMass (l : ℝ) (μ : Measure Belief) : ℝ :=
  sSup {m | ∃ ν : Measure Belief, ν ≤ μ ∧ IsIC l ν ∧ mass ν = m}

/-- The greedy policy of Definition 2 (arXiv:2407.13964v1, p. 12 (PDF 12)): in every period
`t = 1, …, T` the rule stops according to the greedy policy with respect to the remaining mass
`μ_t = P_{X_t}[· | τ ≥ t] P[τ ≥ t]`, i.e. the stopped measure is the greedy measure of the
continuation measure. -/
def IsGreedyRule (l : ℝ) (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (τ : ℕ → (ℕ → Belief) → ℝ) : Prop :=
  IsStoppingRule T τ ∧
    ∀ t, InHorizon T t → IsGreedyMeasure l (contLaw μ₁ σ τ t) (stopLaw μ₁ σ τ t)

end PersuadeLearn


