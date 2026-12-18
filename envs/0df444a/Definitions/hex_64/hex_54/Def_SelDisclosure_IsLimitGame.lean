-- Prove2me | Definitions.hex_64.hex_54.Def_SelDisclosure_IsLimitGame
-- name    : SelDisclosure_IsLimitGame
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:16.186317+00:00
-- url     : https://prove2.me/theorems/64540099-f597-5dbf-bfa3-450cf68e7c25
-- title:
--   Limit game of the finite-data games (Definition 6.1, read through Appendix E)
-- statement:
--   **Definition 6.1.** $\mathcal G(\Theta,\mathcal D,\beta_0,\{f_j\},G)$ is the limit game for the finite-data games $\mathcal G(\Theta,\mathcal D,\beta_0,\{f_j\},G_N)$, $N=1,2,\dots$, if the distribution of the data fraction $n/N$ converges uniformly to $G$.
--
--   **Formalization Note** The printed condition "$NG_N(n/N)\to_{unif}G(\mu)$" is garbled; following Appendix E ($\sup_{n,j}|G^j_N(n)-G_j(n)|\to0$) it is read as uniform convergence of the CDF at the grid points: $\sup_{j,\,0\le n\le N}|\Pr_{G_N}(n'\le n)-G_j(n/N)|\to0$. The density reading implies this one, and since $G_j$ is continuous it is equivalent to uniform convergence of the CDFs on $\mathbb R$.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Definition 6.1, p. 24 (PDF 25); Appendix E, p. 47 (PDF 48)

import Mathlib
import Definitions.hex_68.hex_dd.Def_SelDisclosure_Game

open MeasureTheory

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- Limit game (Gao, arXiv:2204.07191v3, Definition 6.1, p. 24 (PDF 25), read through
Appendix E, p. 47 (PDF 48)): the continuum game `G` is the limit game of the finite-data games
`𝒢_N(Θ, 𝒟, β₀, {f_j}, G_N)`, `N = 1, 2, …` (same states, outcomes, prior and `f_j` as `G`;
`GN N` is the law of the number of observations in `𝒢_N`) if the CDF of the data fraction
`n / N` converges uniformly to the CDF of `μ`:
`sup_{j, 0 ≤ n ≤ N} |P_{G_N}(n' ≤ n) − G_j(n/N)| → 0`. -/
def IsLimitGame (G : Game J D) (GN : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j : Fin J, ∀ n ≤ N,
    |∑ i ∈ Finset.range (n + 1), GN N i - ∫ μ in Set.Iic ((n : ℝ) / N), G.g j μ| < ε

end SelDisclosure


