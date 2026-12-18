-- Prove2me | Definitions.hex_70.hex_19.Def_PriorAgnosticAgg_Phi
-- name    : PriorAgnosticAgg_Phi
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T08:51:19.796135+00:00
-- url     : https://prove2.me/theorems/701991a7-5cf4-5e49-bfe3-dac05de6d46b
-- title:
--   Posterior kernel $\Phi_\lambda(p_1,p_2)$ of the binary-signal regret
-- statement:
--   Fix a state space $\{\theta_1,\theta_2\}$ with $\Delta=\theta_2-\theta_1$, a prior $\lambda=\Pr[\theta=\theta_2]$, and an aggregator $f$.
--
--   For a binary signal with $u=\Pr[s=1\mid\theta_1]$ and $v=\Pr[s=1\mid\theta_2]$, the **marginal** $m(s)$ and the **posterior** $p(s)$ of the high state are
--   $$m(s)=(1-\lambda)\pi(s\mid\theta_1)+\lambda\,\pi(s\mid\theta_2),\qquad p(s)=\frac{\lambda\,\pi(s\mid\theta_2)}{m(s)},$$
--   with $p(s)=0$ when $m(s)=0$.
--
--   For two posteriors $p_1,p_2\in[0,1]$, the **weight** $w_\lambda(p_1,p_2)$ and the **kernel** $\Phi_\lambda(p_1,p_2)$ are
--   $$w_\lambda(p_1,p_2)=\frac{p_1p_2}{\lambda}+\frac{(1-p_1)(1-p_2)}{1-\lambda},$$
--   $$\Phi_\lambda(p_1,p_2)=w_\lambda(p_1,p_2)\Big(f(\theta_1+\Delta p_1,\theta_1+\Delta p_2)-\theta_1-\Delta\,\frac{p_1p_2/\lambda}{w_\lambda(p_1,p_2)}\Big)^2 .$$
--
--   Here $w_\lambda$ is the density of the joint law of two conditionally independent posteriors with respect to the product of their marginals. The fraction $\frac{p_1p_2/\lambda}{w_\lambda}$ is the Bayesian posterior $p_{12}$ given both signals, and $\theta_1+\Delta p_i$ are the experts' reports. So $\Phi_\lambda$ is $\Delta^2$ times the kernel $\Phi_{\lambda_2}$ of the bilinear regret form in the proof of Lemma 3.3.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3, p. 11, eqns (2)-(3) and the kernel Φ_{λ2} of B_{λ2}(f†|P1,P2)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

/-- Marginal probability `Pr[s] = (1 − λ) π(s | θ₁) + λ π(s | θ₂)` of a binary signal. -/
noncomputable def sigM (lam u v : ℝ) (s : Bool) : ℝ := (1 - lam) * lik u s + lam * lik v s

/-- Posterior probability `p(s) = Pr[θ = θ₂ | s]` of the high state after the binary signal `s`
(`0` when `Pr[s] = 0`). -/
noncomputable def sigP (lam u v : ℝ) (s : Bool) : ℝ := lam * lik v s / sigM lam u v s

/-- The density `p₁p₂/λ + (1 − p₁)(1 − p₂)/(1 − λ)` of the joint law of two conditionally independent
posteriors with respect to the product of their marginals. -/
noncomputable def postW (lam p₁ p₂ : ℝ) : ℝ := p₁ * p₂ / lam + (1 - p₁) * (1 - p₂) / (1 - lam)

/-- The kernel `Φ_λ(p₁, p₂)` of the bilinear regret form (arXiv:2604.24517v2, proof of Lemma 3.3,
p. 11), written in the original state space `{θ₁, θ₂}`: the weight `postW` times the squared error
between `f` at the reports `θ₁ + Δ p_i` and the Bayesian forecast `θ₁ + Δ p₁₂`, `Δ = θ₂ − θ₁`. -/
noncomputable def Phi (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam p₁ p₂ : ℝ) : ℝ :=
  postW lam p₁ p₂ *
    (f (θ₁ + (θ₂ - θ₁) * p₁) (θ₁ + (θ₂ - θ₁) * p₂) -
      (θ₁ + (θ₂ - θ₁) * (p₁ * p₂ / lam / postW lam p₁ p₂))) ^ 2

end PriorAgnosticAgg


