-- Prove2me | Definitions.hex_cb.hex_6e.Def_StochGameMemory_GenUpdate
-- name    : StochGameMemory_GenUpdate
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T03:20:25.640479+00:00
-- url     : https://prove2.me/theorems/cb6e99ed-43a7-5c97-b457-13e14fce3fd8
-- title:
--   Encoded memory law of $\sigma_{\varepsilon,M,\lambda}$
-- statement:
--   Supporting definitions for the memory process $\sigma_{\varepsilon,M,\lambda}$ of Section 4 of Hansen, Ibsen-Jensen and Neyman.
--
--   1. **Level law.** For a level $k\in\mathbb N$ (identified with the scale $s=\gamma^k M$, $\gamma=1+\varepsilon/9$) and a drift $d\in\mathbb R$, the law $\mathrm{levelLaw}(\varepsilon,M,k,d)$ on $\mathbb N$ moves to $k+1$ with probability $\dfrac{d}{s(\gamma-1)}$ when $d>0$, moves to $k-1$ with probability $\dfrac{d}{s(\gamma^{-1}-1)}$ when $d<0$ and $s>M$, and otherwise stays at $k$ (probabilities are clipped into $[0,1]$). This is exactly the memory law printed on p. 10 of the paper, and `sec4Update` is $\mathrm{levelLaw}$ evaluated at the drift $x_i-v_{\lambda_i}(z_{i+1})+\varepsilon/2$.
--
--   2. **Encoded update.** Given a level map $\kappa:\mathbb N\to\mathbb N$, an encoding $\mathrm{enc}:\mathbb N\times Z\to\mathbb N$ and a payoff estimate $\hat x(z_t,m_t,i_t,j_t)$, the update draws a new level $k'$ from $\mathrm{levelLaw}(\varepsilon,M,\kappa(m_t),\hat x-v_{\lambda(\gamma^{\kappa(m_t)}M)}(z_{t+1})+\varepsilon/2)$ and stores the new memory $\mathrm{enc}(k',z_{t+1})$. With $\kappa=\mathrm{id}$, $\mathrm{enc}(k,z)=k$ and $\hat x=r$ it is the memory law of $\sigma_{\varepsilon,M,\lambda}$; when $\hat x$ does not read $z_t$ it is a memory process in the paper's strict sense (the current state is stored in the memory).
--
--   3. **Encoded action rule.** At memory $m$ and state $z$, play $x(\lambda(\gamma^{\kappa(m)}M))(z)$.
--
--   These definitions let one analysis cover both $\sigma_{\varepsilon,M,\lambda}$ itself and the strict memory process used in Theorem 1.
-- source:
--   Hansen, Ibsen-Jensen, Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Section 4, pp. 10-11 (PDF 11-12)

import Mathlib
import Definitions.hex_a9.hex_8b.Def_StochGameMemory_SigmaEML

open MeasureTheory ProbabilityTheory Finset

namespace StochGameMemory

/-- The level law of the memory of `σ_{ε,M,λ}` (arXiv:2505.02623v1, §4, p. 10, PDF 11) from level
`k` (that is `s = γ^k M`) and drift `d`: up to `k + 1` with probability `d/(s(γ − 1))` when
`d > 0`, down to `k − 1` with probability `d/(s(γ^{-1} − 1))` when `d < 0` and `s > M`, and
otherwise stay at `k` (probabilities clipped into `[0, 1]`). It is the body of `sec4Update`. -/
noncomputable def levelLaw (ε M : ℝ) (k : ℕ) (d : ℝ) : PMF ℕ :=
  if 0 < d then
    (coin (clipProb (upFormula ε M k d)) (clipProb_le_one _)).map
      fun up => if up then k + 1 else k
  else if d < 0 ∧ M < sOf ε M k then
    (coin (clipProb (downFormula ε M k d)) (clipProb_le_one _)).map
      fun down => if down then k - 1 else k
  else PMF.pure k

namespace StochasticGame

variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J]

/-- An encoded version of the memory law of `σ_{ε,M,λ}`: the memory `m` carries the level
`κ m`; the drift is `x̂ − v_{λ(s)}(z_{t+1}) + ε/2` with an estimate `x̂(z_t, m, i_t, j_t)` of the
stage payoff; the new level `k'` is drawn from `levelLaw` and stored together with `z_{t+1}` as
the new memory `enc k' z_{t+1}`. With `κ = id`, `enc k z = k` and `x̂ = r` this is `sec4Update`;
with `x̂` not reading `z_t` it is a memory process in the paper's strict sense. -/
noncomputable def encUpdate (Γ : StochasticGame Z I J) (ε M : ℝ) (lamf : ℝ → ℝ)
    (κ : ℕ → ℕ) (enc : ℕ → Z → ℕ) (xhat : Z → ℕ → I → J → ℝ) :
    ℕ → Z → ℕ → I → J → Z → PMF ℕ :=
  fun _ z m a b z' =>
    (levelLaw ε M (κ m) (xhat z m a b - Γ.discValue (lamf (sOf ε M (κ m))) z' + ε / 2)).map
      fun k' => enc k' z'

/-- The action rule of `σ_{ε,M,λ}` read through the level map `κ`: at memory `m` and state `z`
play `x(λ(γ^{κ m} M))(z)`. -/
noncomputable def encAct (ε M : ℝ) (lamf : ℝ → ℝ) (κ : ℕ → ℕ) (x : ℝ → Z → PMF I) :
    MemStrategy Z I ℕ :=
  fun _ z m => x (lamf (sOf ε M (κ m))) z

end StochasticGame

end StochGameMemory


