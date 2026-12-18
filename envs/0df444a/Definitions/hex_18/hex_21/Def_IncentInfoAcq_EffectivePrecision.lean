-- Prove2me | Definitions.hex_18.hex_21.Def_IncentInfoAcq_EffectivePrecision
-- name    : IncentInfoAcq_EffectivePrecision
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:03.264843+00:00
-- url     : https://prove2.me/theorems/1821e5c7-1a5a-5b12-9a0a-9770d88bf32d
-- title:
--   Gaussian prior and unobserved state: effective precisions $\Lambda(\lambda)$ and the induced problem
-- statement:
--   With the prior $N(0, 1/\lambda_0^2)$ and a Gaussian signal, the posterior has precision $\Lambda(\lambda) = \sqrt{\lambda_0^2 + \lambda^2}$ and the expected transfer becomes $E(\Lambda(\lambda); t)$; the agent is to report his posterior mean. With an unobserved state and the principal's signal $s_p \sim N(\theta, 1/\lambda_p^2)$, the agent's posterior about $s_p$ has precision $\Lambda(\lambda) = (1/\lambda_p^2 + 1/\lambda^2)^{-1/2}$ (uniform prior; $\Lambda(0) = 0$) or $(1/\lambda_p^2 + 1/(\lambda^2 + \lambda_0^2))^{-1/2}$ (Gaussian prior). For a given $\Lambda$, $\lambda(t)$, $\pi$, well-posedness and optimality are as in the baseline with expected transfer $E(\Lambda(\lambda); t)$ and $\varphi$ the standard normal density; truthful reporting is required at precision $\Lambda(\lambda(t))$. `IsDstarEff` is $d^* = \min\{d \ge \bar d \mid \Lambda(\lambda(d))d \ge \eta^{-1}(1)\}$.
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, §5.2, p. 24; §5.3, pp. 24–25; proofs of Propositions 2–3, pp. 56–57

import Mathlib
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- The standard Gaussian density `ϕ(x) = e^{−x²/2}/√(2π)` (arXiv:2410.13978v5, §5.2–5.3). -/
noncomputable def stdGaussian : ℝ → ℝ :=
  fun x => ProbabilityTheory.gaussianPDFReal 0 1 x

/-- Posterior precision with the prior `N(0, 1/λ₀²)` (arXiv:2410.13978v5, §5.2, p. 24):
`Λ(λ) = √(λ₀² + λ²)`. -/
noncomputable def LambdaGauss (lam0 lam : ℝ) : ℝ :=
  Real.sqrt (lam0 ^ 2 + lam ^ 2)

/-- Precision of the agent's posterior about the principal's signal `s_p ∼ N(θ, 1/λ_p²)` under the
uniform prior (arXiv:2410.13978v5, Proposition 3, p. 25, and its proof, p. 56):
`Λ(λ) = (1/λ_p² + 1/λ²)^{−1/2}`, with `Λ(0) = 0` (no information at zero precision). -/
noncomputable def LambdaUnobsUniform (lamp lam : ℝ) : ℝ :=
  if lam = 0 then 0 else (1 / lamp ^ 2 + 1 / lam ^ 2) ^ (-(1 / 2 : ℝ))

/-- Precision of the agent's posterior about `s_p` under the prior `N(0, 1/λ₀²)`
(arXiv:2410.13978v5, Proposition 3, p. 25, and its proof, p. 57):
`Λ(λ) = (1/λ_p² + 1/(λ² + λ₀²))^{−1/2}`. -/
noncomputable def LambdaUnobsGauss (lam0 lamp lam : ℝ) : ℝ :=
  (1 / lamp ^ 2 + 1 / (lam ^ 2 + lam0 ^ 2)) ^ (-(1 / 2 : ℝ))

/-- `λ(t)` when the expected transfer at precision `λ` is `E(Λ(λ); t)` (arXiv:2410.13978v5, §5.2,
p. 24: "the expected transfer becomes `E(Λ(λ); t)` instead of `E(λ; t)`"; §5.3, p. 25). -/
noncomputable def inducedPrecisionEff (ϕ Λ c t : ℝ → ℝ) : ℝ :=
  precisionOf (fun lam => E ϕ (Λ lam) t) c

/-- `π(t) ≥ 0` with expected transfer `E(Λ(λ); t)`. -/
def ParticipatesEff (ϕ Λ c t : ℝ → ℝ) : Prop :=
  ParticipatesFor (fun lam => E ϕ (Λ lam) t) c

/-- Well-posedness of the agent's problem with expected transfer `E(Λ(λ); t)`. -/
def WellPosedEff (ϕ Λ c : ℝ → ℝ) : Prop :=
  ∀ t, IsAdmissible t → WellPosedFor (fun lam => E ϕ (Λ lam) t) c

/-- An optimal transfer with expected transfer `E(Λ(λ); t)` (§5.2–5.3): maximal induced precision
among admissible transfers, and truthful reporting of the posterior mean, i.e. the zero report
displacement is optimal at the posterior precision `Λ(λ(t))`. -/
def IsOptimalEff (ϕ Λ c t : ℝ → ℝ) : Prop :=
  IsAdmissible t ∧ (∀ t', IsAdmissible t' → inducedPrecisionEff ϕ Λ c t' ≤ inducedPrecisionEff ϕ Λ c t) ∧
    IsTruthful ϕ (Λ (inducedPrecisionEff ϕ Λ c t)) t

/-- `d* = min{d ≥ d̄ | Λ(λ(d)) d ≥ η⁻¹(1)}` with `d̄ = min{d ≥ 0 | π(d) ≥ 0}`, for expected transfer
`E(Λ(λ); t)` (arXiv:2410.13978v5, Propositions 2 and 3, pp. 24–25): both minima exist and the
second equals `d*`. -/
def IsDstarEff (ϕ Λ c : ℝ → ℝ) (dstar : ℝ) : Prop :=
  ∃ dbar, IsLeast {d | 0 ≤ d ∧ ParticipatesEff ϕ Λ c (cutoff d)} dbar ∧
    IsLeast {d | dbar ≤ d ∧ etaInv ϕ 1 ≤ Λ (inducedPrecisionEff ϕ Λ c (cutoff d)) * d} dstar

end IncentInfoAcq


