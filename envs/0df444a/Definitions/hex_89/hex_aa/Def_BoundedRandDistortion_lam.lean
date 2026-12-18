-- Prove2me | Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam
-- name    : BoundedRandDistortion_lam
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:49.486326+00:00
-- url     : https://prove2.me/theorems/89aa2b27-550a-51d8-bdd9-378f01b47c5f
-- title:
--   $\lambda(\theta,k,\varepsilon)$, $L_k$ and the feasibility constraints of Lemma 6.3
-- statement:
--   $\lambda(\theta,k,\varepsilon)=\frac{\theta}{1-\theta}\big(\frac1{\theta(k+1)}+\frac\varepsilon\theta\big)^{1/k}$ (real $k$-th root) and $L_k=\ln(k/4)/k$. A value $\lambda$ is feasible if $p\le\max\{\frac\lambda\theta(1-\theta),\frac\lambda\theta(1-(\frac1{k+1}+\varepsilon)p^{-k})\}$ for all $p\in[0,1]$; the constraint at $p=0$ (where $p^{-k}=+\infty$) is written as $\lambda\ge0$.
-- source:
--   arXiv:2602.08871v2, Lemma 6.3, PDF p. 30; Appendix B, PDF p. 46

import Mathlib

set_option autoImplicit false

noncomputable section

namespace BoundedRandDistortion

/-- `λ(θ, k, ε) = θ/(1−θ) · (1/(θ(k+1)) + ε/θ)^{1/k}` (Lemma 6.3, PDF p. 30; Appendix B,
PDF p. 46), with the real `k`-th root `Real.rpow`. It is used for `θ ∈ (1/2, 1)`, `ε > 0`,
`k ≥ 7`, where the base is positive and `1 − θ ≠ 0`. -/
def lam (θ : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  θ / (1 - θ) * (1 / (θ * ((k : ℝ) + 1)) + ε / θ) ^ ((1 : ℝ) / (k : ℝ))

/-- `L_k = ln(k/4)/k` (Appendix B, PDF p. 46). -/
def Lk (k : ℕ) : ℝ :=
  Real.log ((k : ℝ) / 4) / (k : ℝ)

/-- The constraints of Lemma 6.3 / Claim A.1 on `λ`:
`p ≤ max{(λ/θ)(1−θ), (λ/θ)(1 − (1/(k+1) + ε) p^{−k})}` for all `p ∈ [0,1]`.
At `p = 0` the term `p^{−k}` is `+∞`, so that constraint says `0 ≤ (λ/θ)(1−θ)`, i.e. `λ ≥ 0`
(for `θ ∈ (1/2,1)`); it is written as `0 ≤ λ`, and the constraint for `p ∈ (0,1]` is literal. -/
def IsFeasibleLambda (θ : ℝ) (k : ℕ) (ε : ℝ) (l : ℝ) : Prop :=
  0 ≤ l ∧ ∀ p ∈ Set.Ioc (0 : ℝ) 1,
    p ≤ max (l / θ * (1 - θ)) (l / θ * (1 - (1 / ((k : ℝ) + 1) + ε) * (p ^ k)⁻¹))

end BoundedRandDistortion


