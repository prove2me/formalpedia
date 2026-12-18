-- Prove2me | Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
-- name    : PriorAgnosticAgg_binRegret
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T07:07:08.951946+00:00
-- url     : https://prove2.me/theorems/d4a21d97-26ff-5237-b601-740fdc26212b
-- title:
--   Regret on a binary-signal conditionally independent structure
-- statement:
--   The regret of an aggregation function on a **conditionally independent information structure with binary signals**, written out as an explicit function of seven parameters. This is the objective of the finite-dimensional optimization in the proof of Theorem 3.2.
--
--   Fix a state space $\Theta=\{\theta_1,\theta_2\}$ and a prior $\lambda=\Pr[\theta=\theta_2]$. Each expert $i\in\{1,2\}$ receives a binary signal $s_i\in\{0,1\}$ with
--   $$u_i=\Pr[s_i=1\mid\theta_1],\qquad v_i=\Pr[s_i=1\mid\theta_2],$$
--   and the two signals are independent given the state. Write $\pi_i(s\mid\theta)$ for these signal probabilities. The joint signal probability, the reports and the omniscient forecast are
--
--   $$\Pr[s_1,s_2]=(1-\lambda)\,\pi_1(s_1\mid\theta_1)\,\pi_2(s_2\mid\theta_1)+\lambda\,\pi_1(s_1\mid\theta_2)\,\pi_2(s_2\mid\theta_2),$$
--
--   $$x_i(s_i)=\mathbb E[\theta\mid s_i]=\frac{(1-\lambda)\pi_i(s_i\mid\theta_1)\,\theta_1+\lambda\,\pi_i(s_i\mid\theta_2)\,\theta_2}{(1-\lambda)\pi_i(s_i\mid\theta_1)+\lambda\,\pi_i(s_i\mid\theta_2)},$$
--
--   and $f^{\mathrm{Bayes}}(s_1,s_2)=\mathbb E[\theta\mid s_1,s_2]$, the analogous weighted average with the joint weights. The defined quantity is
--
--   $$\mathrm{binRegret}(f;\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)=\sum_{s_1,s_2\in\{0,1\}}\Pr[s_1,s_2]\,\big(f(x_1(s_1),x_2(s_2))-f^{\mathrm{Bayes}}(s_1,s_2)\big)^2 .$$
--
--   By Lemma 2.1 this is the regret $L(f\mid\Theta,\pi)$ of the binary-signal structure. By the reduction of Lemma 3.3 (which keeps the prior fixed), the worst-case regret of $f$ over conditionally independent structures is the supremum of this function over its seven parameters.
--
--   **Formalization Note.** Signals are indexed by `Bool` (`true` plays the role of $s_i=1$). `lik u s` is the signal likelihood and `wavg w₁ w₂ θ₁ θ₂` the weighted average $(w_1\theta_1+w_2\theta_2)/(w_1+w_2)$. With Lean's convention $x/0=0$, a weighted average with two zero weights is $0$; it only appears in terms whose weight $\Pr[s_1,s_2]$ is $0$.
-- source:
--   Chen, Peng, Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, proof of Theorem 3.2, pp. 11-12 (the seven-variable program for Reg_{Π_CI}[f_α]); Lemma 2.1 (p. 7) for the squared-difference form

import Mathlib

namespace PriorAgnosticAgg

/-- Likelihood of a binary signal `s` when `Pr[s = true] = u`
(arXiv:2604.24517v2, proof of Theorem 3.2, p. 11). -/
def lik (u : ℝ) (s : Bool) : ℝ := if s then u else 1 - u

/-- The weighted average `(w₁ θ₁ + w₂ θ₂) / (w₁ + w₂)` of the two state values; with Lean's convention
`x / 0 = 0` it is `0` when both weights vanish (such terms always carry weight `0` below). -/
noncomputable def wavg (w₁ w₂ θ₁ θ₂ : ℝ) : ℝ := (w₁ * θ₁ + w₂ * θ₂) / (w₁ + w₂)

/-- The regret `L(f | Θ, π)` of an aggregation function `f` on a conditionally independent structure
with binary signals (arXiv:2604.24517v2, proof of Theorem 3.2, pp. 11-12):
state space `Θ = {θ₁, θ₂}`, prior `Pr[θ = θ₂] = lam`, and for expert `i` the signal probabilities
`u_i = Pr[s_i = true | θ₁]`, `v_i = Pr[s_i = true | θ₂]`.  It equals
`∑_{s₁,s₂} Pr[s₁,s₂] (f(x₁(s₁), x₂(s₂)) − f^Bayes(s₁,s₂))²` with
`Pr[s₁,s₂] = (1−lam) π₁(s₁|θ₁) π₂(s₂|θ₁) + lam π₁(s₁|θ₂) π₂(s₂|θ₂)`, the reports
`x_i(s_i) = E[θ | s_i]` and the omniscient forecast `f^Bayes(s₁,s₂) = E[θ | s₁, s₂]`. -/
noncomputable def binRegret (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) : ℝ :=
  ∑ s₁ : Bool, ∑ s₂ : Bool,
    ((1 - lam) * lik u₁ s₁ * lik u₂ s₂ + lam * lik v₁ s₁ * lik v₂ s₂) *
      (f (wavg ((1 - lam) * lik u₁ s₁) (lam * lik v₁ s₁) θ₁ θ₂)
          (wavg ((1 - lam) * lik u₂ s₂) (lam * lik v₂ s₂) θ₁ θ₂)
        - wavg ((1 - lam) * lik u₁ s₁ * lik u₂ s₂) (lam * lik v₁ s₁ * lik v₂ s₂) θ₁ θ₂) ^ 2

end PriorAgnosticAgg


