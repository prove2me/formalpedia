-- Prove2me | Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU
-- name    : SelectiveDisclosure_cavU
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:11:11.088955+00:00
-- url     : https://prove2.me/theorems/b6825cb8-daa9-51ad-8b16-06fd2128592d
-- title:
--   Commitment value at an arbitrary belief, splits, and Bayes' rule
-- statement:
--   Three objects used for continuation values after deviations, where interim beliefs need not have full support.
--
--   1. **Splits.** A distribution of beliefs $\sigma\in\Delta(\Delta(\Theta))$ is a *split* of a belief vector $\mu\in\mathbb R^\Theta$ if its mean is $\mu$: $\int\pi(\theta)\,d\sigma(\pi)=\mu(\theta)$ for every $\theta$.
--   2. **Commitment value at a belief.** For an environment $E$ and a belief $\mu$,
--   $$
--   \operatorname{cav}\bar u(\mu)=\sup\Big\{\mathbb E_{\pi\sim\sigma}\bar u(\pi)\;:\;\sigma\text{ a split of }\mu\Big\},
--   $$
--   the concavification of $\bar u$ at $\mu$. At the prior it is the source's $\overline V(\pi_0)$, but it is defined for every belief, including beliefs without full support.
--   3. **Bayes' rule.** For an experiment $e$ ($e(\cdot\mid\theta)\in\Delta(\mathbb N)$) and an outcome $s$, the posterior of $\mu$ is
--   $$
--   \mu_s(\theta)=\frac{\mu(\theta)\,e(s\mid\theta)}{\sum_{\theta'}\mu(\theta')\,e(s\mid\theta')}.
--   $$
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), Section 3, eq. (1) (p. 8): V-bar as the concavification of u-bar, evaluated at interim beliefs

import Mathlib
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy

open MeasureTheory

namespace SelectiveDisclosure

/-- `σ` is a split of the belief vector `μ`: a distribution of beliefs whose mean is `μ`. -/
def IsSplitOf {Θ : Type*} [Fintype Θ] (μ : Θ → ℝ) (σ : ProbabilityMeasure (Belief Θ)) : Prop :=
  ∀ θ, ∫ π, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ)) = μ θ

namespace Environment

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] (E : Environment Θ A)

/-- The commitment value at an arbitrary belief `μ` (not necessarily of full support): the
concavification of `ū` at `μ`, `sup { E_σ ū : σ a split of μ }`. -/
noncomputable def cavU (μ : Θ → ℝ) : ℝ :=
  sSup {v | ∃ σ : ProbabilityMeasure (Belief Θ), IsSplitOf μ σ ∧ E.expUBar σ = v}

end Environment

/-- Bayes' rule: the posterior of the belief `μ` after outcome `s` of experiment `e`. -/
noncomputable def postOf {Θ : Type*} [Fintype Θ] (μ : Θ → ℝ) (e : Experiment Θ) (s : ℕ) (θ : Θ) : ℝ :=
  μ θ * (e θ s).toReal / ∑ θ', μ θ' * (e θ' s).toReal

end SelectiveDisclosure


