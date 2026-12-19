-- Prove2me | Definitions.hex_bb.hex_7c.Def_UnstructuredDemand_Case1Lin
-- name    : UnstructuredDemand_Case1Lin
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T15:39:50.093733+00:00
-- url     : https://prove2.me/theorems/bb7c1307-581e-5309-b482-d6f801378ddb
-- title:
--   Market and microdata parts of the Case 1 linear term and their conditional variances
-- statement:
--   In the combined market/microdata setting (Case 1), fix $\mathcal M$-measurable weights $c\in\mathbb R^{d_z}$ and $d_1,\dots,d_\tau\in\mathbb R^{d_m}$. The linear term of expansion (28) splits into a market part and a microdata part:
--
--   $$
--   L^{A}_n(c)=\frac{1}{\sqrt n}\sum_{i=1}^{n}\big(k_i(\gamma_0)-\kappa_0-c'm_i(\gamma_0)\big),\qquad
--   L^{M}_n(d)=\sqrt n\sum_{t=1}^{\tau} d_t'\big(\bar m_t-m_t(\gamma_0)\big).
--   $$
--
--   Here $k_i$ is the counterfactual of market $i$, $m_i$ its aggregate moment, $\bar m_t$ the average of the $N_t(n)$ micro observations of microdata market $t$, and $m_t(\gamma_0)$ the model-implied micro moment. The corresponding conditional variances are
--
--   $$
--   \sigma^2_A(c)=\operatorname{Var}(k_1(\gamma_0))+c'Vc-2c'K,\qquad
--   \sigma^2_M(d)=\sum_{t=1}^{\tau} r_t\, d_t'V_t\,d_t ,
--   $$
--
--   where $V$ is the covariance of the aggregate moments, $K=\mathbb E[k\,m]$, $V_t$ is the conditional micro covariance and $r_t=\lim n/N_t(n)$. Their sum is the variance $\operatorname{Var}(k)+c'Vc-2c'K+\sum_t r_t d_t'V_td_t$ of the class-$\mathcal K$ estimator with weights $(c,d)$.
--
--   These are the two pieces of the term $T_{1,T}$ in the proof of Proposition 1, whose joint $\mathcal M$-stable limit is mixed Gaussian.
--
--   **Formalization Note** Lean names: `marketLin`, `microLin`, `marketVar`, `microVar` in namespace `UnstructuredDemand.C1`. The weights are functions of $\omega$ so that they can be $\mathcal M$-measurable.
-- source:
--   Hong et al., From Unstructured Data to Demand Counterfactuals, arXiv:2601.05374v2, eq. (28) and the proof of Proposition 1, pp. 45-46 (PDF 46-47), term T_{1,T}

import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1
import Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace UnstructuredDemand.C1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}

/-- The market (aggregate) part of the linear term in (28). -/
noncomputable def marketLin (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    (c : Ω → Vec dz) (n : ℕ) (w : Ω) : ℝ :=
  ((n : ℝ) / Real.sqrt n) * scalarMean (fun i : Fin n ↦
    E.marketK i E.γ0 w - case1Kappa0 E μ - dotProduct (c w) (E.aggregateMoment i E.γ0 w))

/-- The microdata part of the linear term in (28). -/
noncomputable def microLin (E : Case1Experiment Ω dγ dz dm dMarket τ)
    (d : Ω → Fin τ → Vec dm) (n : ℕ) (w : Ω) : ℝ :=
  Real.sqrt n * ∑ t : Fin τ, dotProduct (d w t) (microBar E n t w - E.microModel t E.γ0 w)

/-- Conditional variance of the market part: `Var(k - c'm)` at frozen `c`. -/
noncomputable def marketVar (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    (c : Vec dz) : ℝ :=
  variance (E.marketK 0 E.γ0) μ + quadForm (case1V E μ) c - 2 * dotProduct c (case1K E μ)

/-- Conditional variance of the micro part. -/
noncomputable def microVar (E : Case1Experiment Ω dγ dz dm dMarket τ)
    (d : Ω → Fin τ → Vec dm) (w : Ω) : ℝ :=
  ∑ t : Fin τ, E.r t * quadForm (E.microCov t w) (d w t)

end UnstructuredDemand.C1


