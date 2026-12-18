-- Prove2me | Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
-- name    : PriorAgnosticAgg_MarginalAgg
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:13.809514+00:00
-- url     : https://prove2.me/theorems/c16c073e-6f5e-5974-8208-000725546cac
-- title:
--   Section 5 — aggregators that know the marginal forecast distributions
-- statement:
--   In Section 5 the aggregator additionally knows each expert's marginal forecast distribution, the law of $x_i(s_i)$ under $\pi$, but still not $\Theta$, the prior or the joint structure. A marginal-aware aggregator is therefore a rule $g$ assigning to each pair of probability laws $(P_1, P_2)$ on $\mathbb R$ an aggregation function $g(P_1, P_2)$; on an instance its regret is $L(g(P_1^\pi, P_2^\pi) \mid \Theta, \pi)$, where $P_i^\pi$ is the law of expert $i$'s report. Its worst-case regret over a class is the supremum of these regrets.
--
--   **Formalization Note** The report laws are push-forwards of $\pi$ under the (measurable) report functions.
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Section 5, p. 19

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u

namespace PriorAgnosticAgg

open MeasureTheory

namespace Instance

variable (I : Instance.{u})

/-- Expert 1's marginal forecast distribution: the law of the report `x₁(s₁)` under `π`, a probability
measure on `ℝ` (supported in `[0,1]`). -/
noncomputable def reportLaw₁ : Measure ℝ := I.law.map I.report₁

/-- Expert 2's marginal forecast distribution: the law of `x₂(s₂)` under `π`. -/
noncomputable def reportLaw₂ : Measure ℝ := I.law.map I.report₂

end Instance

/-- A marginal-aware aggregator (arXiv:2604.24517v2, Section 5, p. 19): it knows each expert's marginal
forecast distribution, and nothing else about `(Θ, π)`, so it is a rule mapping the pair of report
laws to an aggregation function of the two reports. -/
abbrev MarginalAgg : Type := Measure ℝ → Measure ℝ → ℝ → ℝ → ℝ

/-- Every aggregation function a marginal-aware aggregator can pick maps `[0,1]²` into `[0,1]`. -/
def IsMarginalAgg (g : MarginalAgg) : Prop := ∀ P₁ P₂ : Measure ℝ, IsAggFn (g P₁ P₂)

/-- Regret of a marginal-aware aggregator on `(Θ, π)`: the regret `L(f | Θ, π)` of the aggregation
function `f` it selects from the two marginal forecast distributions of `π`. -/
noncomputable def regretM (g : MarginalAgg) (I : Instance.{u}) : ℝ :=
  regret (g I.reportLaw₁ I.reportLaw₂) I

/-- Worst-case regret of a marginal-aware aggregator over a class of instances,
`sup_{Θ, π ∈ Π} L(g(P₁^π, P₂^π) | Θ, π)`, in `EReal`. -/
noncomputable def RegM (g : MarginalAgg) (P : Instance.{u} → Prop) : EReal :=
  ⨆ (I : Instance.{u}) (_ : P I), ((regretM g I : ℝ) : EReal)

end PriorAgnosticAgg


