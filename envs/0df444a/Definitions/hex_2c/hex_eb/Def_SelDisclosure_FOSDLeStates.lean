-- Prove2me | Definitions.hex_2c.hex_eb.Def_SelDisclosure_FOSDLeStates
-- name    : SelDisclosure_FOSDLeStates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:07.171206+00:00
-- url     : https://prove2.me/theorems/2cebaa3b-e4f5-5ac9-9d4d-96c734992746
-- title:
--   First-order stochastic dominance of state priors and of data-mass densities
-- statement:
--   For priors over the real states: $\beta_0\le_{FOSD}\beta_0'$ iff $\sum_{\theta_j\le x}\beta_0'(\theta_j)\le\sum_{\theta_j\le x}\beta_0(\theta_j)$ for every real $x$. For data-mass densities: $g'\le_{FOSD}g$ iff $\int_{-\infty}^x g\le\int_{-\infty}^x g'$ for every $x$.
--
--   **Formalization Note** Minimal local definitions (the platform's FOSD definitions are tied to other models and orders); dominance over states is with respect to the values $\theta_j$, so tied states are pooled.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Claim 8, p. 20 (PDF 21)

import Mathlib

open MeasureTheory

namespace SelDisclosure

variable {J : ℕ}

/-- First-order stochastic dominance of priors over the real states `θ_j`
(Gao, arXiv:2204.07191v3, Claim 8, p. 20 (PDF 21)): `β₀ ≤_FOSD β₀'` iff the CDF of `θ` under
`β₀'` lies below the one under `β₀`, `∑_{θ_j ≤ x} β₀'(θ_j) ≤ ∑_{θ_j ≤ x} β₀(θ_j)` for all
`x ∈ ℝ`. -/
def FOSDLeStates (θ : Fin J → ℝ) (p p' : Fin J → ℝ) : Prop :=
  ∀ x : ℝ, ∑ j ∈ Finset.univ.filter (fun j => θ j ≤ x), p' j ≤
    ∑ j ∈ Finset.univ.filter (fun j => θ j ≤ x), p j

/-- First-order stochastic dominance of data-mass densities (Claim 8): `g' ≤_FOSD g` iff
`∫_{(-∞, x]} g ≤ ∫_{(-∞, x]} g'` for all `x` (the CDF of `g` lies below that of `g'`). -/
def FOSDLeDensity (g' g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ∫ μ in Set.Iic x, g μ ≤ ∫ μ in Set.Iic x, g' μ

end SelDisclosure


