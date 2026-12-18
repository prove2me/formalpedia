-- Prove2me | Definitions.hex_47.hex_4e.Def_GeneralSocialAgents_Lambda
-- name    : GeneralSocialAgents_Lambda
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:04.10471+00:00
-- url     : https://prove2.me/theorems/474e52d3-2dee-5b54-9dd3-20b70f9259e2
-- title:
--   Settings, response distributions, Λ(x), Λ̄, V_x, σ² and Assumptions 1 and 3 (§4, Eqs. (1)–(2))
-- statement:
--   A finite pool of settings $X$, a countable set $Y$ of allowable responses, a distribution $\pi$ on $X$, the true human response pmf $P(\cdot\mid x)$ and the predictive pmfs $\hat P_{\theta'}(\cdot\mid x)$, $\hat P_{\theta''}(\cdot\mid x)$ of two fixed models. The log ratio is $r(x,y)=\log\hat P_{\theta'}(y\mid x)-\log\hat P_{\theta''}(y\mid x)$; $\ell(x;\theta)=\mathbb E_{y\sim P(\cdot\mid x)}[\log\hat P_\theta(y\mid x)]$; $\Lambda(x)=\mathbb E_{y\sim P(\cdot\mid x)}[r(x,y)]$ (Eq. (1)); $\bar\Lambda=\mathbb E_{x\sim\pi}[\Lambda(x)]=\sum_x\pi(x)\Lambda(x)$ (Eq. (2)); $V_x=\mathrm{Var}_{y\sim P(\cdot\mid x)}[r(x,y)]$; and, for a number $m_x$ of human responses per setting, $\sigma^2=\mathrm{Var}_{x\sim\pi}[\Lambda(x)]+\mathbb E_{x\sim\pi}[V_x/m_x]$. Assumption 1's support condition is $\pi(x)>0$ for all $x$. Assumption 3: whenever $P(y\mid x)>0$, both $\hat P_{\theta'}(y\mid x)>0$ and $\hat P_{\theta''}(y\mid x)>0$; and $\mathbb E_{x\sim\pi}\{\mathbb E_{y\sim P(\cdot\mid x)}[r(x,y)^2]\}<\infty$.
--
--   Differences from the source:
--   - encoding: Λ(x) = ℓ(x;θ′) − ℓ(x;θ″), ℓ(x;θ) = E_{y∼P(·|x)} log P̂_θ(y|x) → Λ(x) = E_{y∼P(·|x)}[log P̂_θ′(y|x) − log P̂_θ″(y|x)]; reason: equal whenever both ℓ are finite; defined even when both are −∞ on an infinite Y
--   - encoding: ℓ(x;θ) is an expected log probability that may equal −∞ → `expectedLogLik` is the EReal-valued negative expectation of the nonnegative log loss, with −∞ when the predictive pmf vanishes on a set of positive human probability; reason: preserves log 0 = −∞ instead of Lean's Real.log 0 = 0 and avoids the Bochner integral's zero value for non-integrable functions
--   - encoding: Y a set of allowable responses, P, P̂_θ distributions on Y, X = {x1, …, xM} → Y a countable type and X a finite type, both with the discrete σ-algebra; distributions are PMFs with ℝ≥0∞ values; reason: standard encoding of discrete distributions; no instance changes
--   - generalization: the paper fixes a finite setting pool X and a countable discrete response set Y → the pointwise `logRatio`, `Lambda`, `Vx`, and `expectedLogLik` declarations are reusable for arbitrary X and measurable Y; reason: every source instance is recovered by the finite/countable discrete typeclass assumptions on all claim-bearing theorems
-- source:
--   arXiv:2508.17407v5, §4, Equations (1)–(2), Assumptions 1 and 3, Proposition 1, pp. 23–24 (PDF 24–25)

import Mathlib

/-!
# General Social Agents (arXiv:2508.17407v5): the comparative predictive power Λ (§4, pp. 23–24)

`X` is the finite pool of settings `{x₁, …, x_M}` and `Y` the countable set of allowable
responses (both carry the discrete σ-algebra). `π : PMF X` is the distribution over settings,
`P x : PMF Y` the true human response distribution `P(·|x)`, and `Q₁ x`, `Q₂ x : PMF Y` the fixed
predictive distributions `P̂_{θ′}(·|x)` and `P̂_{θ″}(·|x)` of two models `θ′`, `θ″`.

Equations (1)–(2) (p. 23, PDF 24): `ℓ(x;θ) = E_{y∼P(·|x)}[log P̂_θ(y|x)]`,
`Λ(x) = ℓ(x;θ′) − ℓ(x;θ″)`, `Λ̄ = E_{x∼π}[Λ(x)]`. `Λ(x)` is encoded as the expectation of the log
ratio `log P̂_{θ′}(y|x) − log P̂_{θ″}(y|x)`, which equals `ℓ(x;θ′) − ℓ(x;θ″)` whenever both are
finite and is defined even when both are `−∞` on an infinite `Y`.
Proposition 1 (p. 24, PDF 25): `V_x = Var_{y∼P(·|x)}[log P̂_{θ′}(y|x) − log P̂_{θ″}(y|x)]` and
`σ² = Var_{x∼π}[Λ(x)] + E_{x∼π}[(1/m_x) V_x]`.
Assumptions 1 (full-support half) and 3 (p. 24, PDF 25).
-/

namespace GeneralSocialAgents

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {X Y : Type*}

/-- The log predictive ratio `log P̂_{θ′}(y|x) − log P̂_{θ″}(y|x)` (Lean's `Real.log` of the
real-valued probabilities; it is only evaluated where the positivity half of Assumption 3 makes
both probabilities positive, or weighted by `P(y|x) = 0`). -/
noncomputable def logRatio (Q₁ Q₂ : X → PMF Y) (x : X) (y : Y) : ℝ :=
  Real.log (Q₁ x y).toReal - Real.log (Q₂ x y).toReal

/-- Equation before (1): the extended-real expected log-likelihood
`ℓ(x;θ) = E_{y∼P(·|x)}[log P̂_θ(y|x)]`.  It is the negative expectation of the
nonnegative log loss, with `-∞` when `Q x` assigns probability zero to a set of positive
`P x`-probability.  This avoids both `Real.log 0 = 0` and the Bochner integral's value `0` for a
non-integrable function. -/
noncomputable def expectedLogLik [MeasurableSpace Y] (P Q : X → PMF Y) (x : X) : EReal :=
  - ((∫⁻ y, if Q x y = 0 then ⊤ else ENNReal.ofReal (-Real.log (Q x y).toReal)
      ∂(P x).toMeasure) : EReal)

/-- Equation (1): `Λ(x) = E_{y∼P(·|x)}[log P̂_{θ′}(y|x) − log P̂_{θ″}(y|x)]`. -/
noncomputable def Lambda [MeasurableSpace Y] (P Q₁ Q₂ : X → PMF Y) (x : X) : ℝ :=
  ∫ y, logRatio Q₁ Q₂ x y ∂(P x).toMeasure

/-- Equation (2): the population estimand `Λ̄ = E_{x∼π}[Λ(x)] = ∑ₓ π(x) Λ(x)`. -/
noncomputable def LambdaBar [Fintype X] [MeasurableSpace Y] (π : PMF X) (P Q₁ Q₂ : X → PMF Y) :
    ℝ :=
  ∑ x, (π x).toReal * Lambda P Q₁ Q₂ x

/-- `V_x = Var_{y∼P(·|x)}[log P̂_{θ′}(y|x) − log P̂_{θ″}(y|x)]` (Proposition 1). -/
noncomputable def Vx [MeasurableSpace Y] (P Q₁ Q₂ : X → PMF Y) (x : X) : ℝ :=
  variance (logRatio Q₁ Q₂ x) (P x).toMeasure

/-- `σ² = Var_{x∼π}[Λ(x)] + E_{x∼π}[(1/m_x) V_x]` (Proposition 1), for the number `m x` of
human responses collected at setting `x`. -/
noncomputable def sigmaSq [Fintype X] [MeasurableSpace X] [MeasurableSpace Y] (π : PMF X)
    (P Q₁ Q₂ : X → PMF Y) (m : X → ℕ) : ℝ :=
  variance (Lambda P Q₁ Q₂) π.toMeasure + ∑ x, (π x).toReal * ((m x : ℝ)⁻¹ * Vx P Q₁ Q₂ x)

/-- The full-support half of Assumption 1: `π(x) > 0` for all `x ∈ X`. -/
def FullSupport (π : PMF X) : Prop :=
  ∀ x, 0 < π x

/-- Assumption 3 (Positivity and finite second moment), p. 24 (PDF 25): whenever `P(y|x) > 0`,
then `P̂_{θ′}(y|x) > 0` and `P̂_{θ″}(y|x) > 0`; moreover
`E_{x∼π}{E_{y∼P(·|x)}[(log P̂_{θ′}(y|x) − log P̂_{θ″}(y|x))²]} < ∞`
(the iterated expectation is written as the sum `∑ₓ π(x) ∑_y P(y|x) (…)²` in `ℝ≥0∞`). -/
def Assumption3 [Fintype X] (π : PMF X) (P Q₁ Q₂ : X → PMF Y) : Prop :=
  (∀ x y, 0 < P x y → 0 < Q₁ x y ∧ 0 < Q₂ x y) ∧
    ∑ x, π x * ∑' y, P x y * ENNReal.ofReal (logRatio Q₁ Q₂ x y ^ 2) < ∞

end GeneralSocialAgents


