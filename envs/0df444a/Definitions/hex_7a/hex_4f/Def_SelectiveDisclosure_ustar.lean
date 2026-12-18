-- Prove2me | Definitions.hex_7a.hex_4f.Def_SelectiveDisclosure_ustar
-- name    : SelectiveDisclosure_ustar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:32.116652+00:00
-- url     : https://prove2.me/theorems/7a4fef6c-32c6-5057-abf4-d4986d73d27c
-- title:
--   Appendix G.1 setup and u*_i from equation (2), with u*_k = +∞
-- statement:
--   **Setup of Appendix G.1** (pp. 31-32, PDF 32-33) for a non-credible interim belief $\pi$ with support $\{\theta_1,\dots,\theta_k\}$: $\pi_j=\pi(\theta_j)>0$ with $\sum_{j\le k}\pi_j=1$, $u_j=u(\theta_j)$ with $u_1\ge\dots\ge u_k$, $u^*=u^s(a^*(\pi))$ with $u_1>u^*$ (non-credible) and $u^*>\sum_j\pi_ju_j$ (full disclosure suboptimal; this gives $u^*>u_k$).
--
--   $u^*_i$ is defined by equation (2), $u^*=\sum_{j\le i}\pi_ju_j+(1-\sum_{j\le i}\pi_j)u^*_i$, for $0\le i<k$ (so $u^*_0=u^*$), and $u^*_k=+\infty$ (extended reals).
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Appendix G.1, pp. 31-32 (PDF 32-33), equation (2)

import Mathlib

namespace SelectiveDisclosure

/-- The standing data of Appendix G.1 (arXiv:2601.05914v1, pp. 31-32, PDF 32-33) for a non-credible
interim belief `π` with `supp(π) = {θ₁, …, θ_k}`: `πv j = π_j = π(θ_j)` and `u j = u_j = u(θ_j)`
for `j ∈ {1, …, k}` (values at other indices are unused), `uS = u* = uˢ(a*(π))`. The hypotheses:
`π_j > 0` with `Σ_{j ≤ k} π_j = 1`; `u₁ ≥ u₂ ≥ … ≥ u_k`; `π` is non-credible, `u₁ > u*`; full
disclosure is suboptimal at `π`, `u* > Σ_j π_j u_j` (this already gives `u* > u_k`, the other half
of the page's `u₁ > u* > u_k`). -/
structure IsG1Setup (k : ℕ) (πv u : ℕ → ℝ) (uS : ℝ) : Prop where
  pos : ∀ j ∈ Finset.Icc 1 k, 0 < πv j
  sum_one : ∑ j ∈ Finset.Icc 1 k, πv j = 1
  antitone : ∀ j ∈ Finset.Icc 1 k, ∀ j' ∈ Finset.Icc 1 k, j ≤ j' → u j' ≤ u j
  noncredible : uS < u 1
  disclosure_suboptimal : ∑ j ∈ Finset.Icc 1 k, πv j * u j < uS

/-- `u*_i`, defined by equation (2) of Appendix G.1 (p. 32, PDF 33),
`u* = Σ_{j ≤ i} π_j u_j + (1 − Σ_{j ≤ i} π_j) u*_i`, i.e.
`u*_i = (u* − Σ_{j ≤ i} π_j u_j)/(1 − Σ_{j ≤ i} π_j)` for `0 ≤ i < k` (so `u*_0 = u*`, the empty
sums), and `u*_k = +∞` as on the page. Under `IsG1Setup` the denominators are positive for
`i < k`. -/
noncomputable def ustar (k : ℕ) (πv u : ℕ → ℝ) (uS : ℝ) (i : ℕ) : EReal :=
  if i < k then
    (((uS - ∑ j ∈ Finset.Icc 1 i, πv j * u j) / (1 - ∑ j ∈ Finset.Icc 1 i, πv j) : ℝ) : EReal)
  else ⊤

end SelectiveDisclosure


