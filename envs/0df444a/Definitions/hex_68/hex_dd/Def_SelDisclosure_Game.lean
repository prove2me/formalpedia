-- Prove2me | Definitions.hex_68.hex_dd.Def_SelDisclosure_Game
-- name    : SelDisclosure_Game
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:24.620402+00:00
-- url     : https://prove2.me/theorems/68dd07f9-dd06-5e0d-b147-b59213549f3e
-- title:
--   Primitives of the disclosure game 𝒢(Θ, 𝒟, β₀, {f_j}, {G_j})
-- statement:
--   A disclosure game has $J$ real states $\theta_1\le\dots\le\theta_J$ (ties allowed) with a common prior $\beta_0$ (a probability vector over the states), a finite set $\mathcal D$ of observable outcomes with, for each state $j$, a distribution $f_j\in\Delta\mathcal D$ of a single observation, and, for each state $j$, a probability density $g_j$ of the sender's data mass $\mu$, supported on $[0,1]$.
--
--   **Formalization Note** States are indexed by `Fin J`; $f_j$ is a nonnegative vector summing to one (no full support). The densities are state-contingent as in Appendix A; the main-text model is the special case $g_j=g$ (`MainTextData`). Each $g_j$ is a nonnegative integrable function vanishing outside $[0,1]$ with integral one; continuity is not built in, it is part of the two standing-assumption predicates `MainTextData` and `GeneralData`.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 2, pp. 4–5 (PDF 5–6), and Appendix A, p. 28 (PDF 29)

import Mathlib

open MeasureTheory

namespace SelDisclosure

/-- The primitives of the disclosure game `𝒢(Θ, 𝒟, β₀, {f_j}, {G_j})` (Gao, *Inference from
Selectively Disclosed Data*, arXiv:2204.07191v3, Section 2, pp. 4–6 (PDF 5–7), and Appendix A,
p. 28 (PDF 29), for the state-contingent data mass).

* `θ j` is the state `θ_j ∈ ℝ`; states are weakly ordered, `θ_1 ≤ … ≤ θ_J` (ties allowed).
* `prior j = β₀(θ_j)` is the common prior over the states (a probability vector; no positivity).
* `𝒟` is the finite outcome set and `f j : 𝒟 → ℝ` the distribution `f_j ∈ Δ𝒟` of one observation
  under state `θ_j` (no full support).
* `g j : ℝ → ℝ` is the density of the data mass `μ` under state `θ_j`; it is supported on `[0,1]`
  (it vanishes outside `[0,1]`) and integrates to one. The main text takes `g_j = g` for every
  `j` (see `MainTextData`); Theorem 15 allows state-contingent densities (see `GeneralData`).
  No continuity is built in: the two standing assumptions are separate predicates. -/
structure Game (J : ℕ) (D : Type*) [Fintype D] where
  θ : Fin J → ℝ
  θ_mono : Monotone θ
  prior : Fin J → ℝ
  prior_nonneg : ∀ j, 0 ≤ prior j
  prior_sum : ∑ j, prior j = 1
  f : Fin J → D → ℝ
  f_nonneg : ∀ j d, 0 ≤ f j d
  f_sum : ∀ j, ∑ d, f j d = 1
  g : Fin J → ℝ → ℝ
  g_nonneg : ∀ j x, 0 ≤ g j x
  g_support : ∀ j x, x ∉ Set.Icc (0 : ℝ) 1 → g j x = 0
  g_integrable : ∀ j, Integrable (g j)
  g_total : ∀ j, ∫ x, g j x = 1

end SelDisclosure


