-- Prove2me | Definitions.hex_a8.hex_2d.Def_UnstructuredDemand_Case2Influence
-- name    : UnstructuredDemand_Case2Influence
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T15:39:50.498772+00:00
-- url     : https://prove2.me/theorems/a82df1e1-eb37-5ac5-9325-1946f335986e
-- title:
--   Influence function of the Case 2 bias-corrected estimator
-- statement:
--   In the individual-choice setting (Case 2), let $V_i(\gamma_0)$ be the covariance matrix of the inside-choice indicators of individual $i$, $\dot\sigma_i(\gamma_0)$ the Jacobian of the inside choice probabilities, $H$ the population Hessian and $\mathbb E[\dot k_i(\gamma_0)]$ the mean gradient of the counterfactual. The population weights are
--
--   $$
--   c_i=V_i(\gamma_0)^{-1}\,\dot\sigma_i(\gamma_0)\,H^{-1}\,\mathbb E[\dot k_i(\gamma_0)],
--   $$
--
--   and the influence summand of individual $i$ is
--
--   $$
--   \zeta_i=k_i(\gamma_0)-\kappa_0+c_i'\big(d_i-\sigma_i(\gamma_0)\big),
--   $$
--
--   where $d_i$ is the vector of inside-choice indicators and $\sigma_i(\gamma_0)$ the inside choice probabilities. The term $T_{1,n}=n^{-1/2}\sum_{i\le n}\zeta_i$ is the leading term of $\sqrt n(\hat\kappa^{bc}-\kappa_0)$ in the proof of Proposition 5.
--
--   **Formalization Note** Lean names: `cPop`, `zeta` in namespace `UnstructuredDemand.C2`.
-- source:
--   Hong et al., From Unstructured Data to Demand Counterfactuals, arXiv:2601.05374v2, proof of Proposition 5, p. 50 (PDF 51), definition of c_i and term T_{1,n}

import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2
import Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace UnstructuredDemand.C2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}

/-- Population weights `c_i = V_i(γ0)⁻¹ σ̇_i(γ0) H⁻¹ E[k̇]`. -/
noncomputable def cPop (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    (i : ℕ) (w : Ω) : Vec J :=
  Matrix.mulVec ((choiceCovariance E i E.γ0 w)⁻¹ * insideJacobian E i E.γ0 w *
    (case2H E μ)⁻¹) (case2KGradientMean E μ)

/-- Influence summand of individual `i`. -/
noncomputable def zeta (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    (i : ℕ) (w : Ω) : ℝ :=
  E.counterfactual i E.γ0 w - case2Kappa0 E μ +
    dotProduct (cPop E μ i w) (insideChoice E i w - insideProbability E i E.γ0 w)

end UnstructuredDemand.C2


