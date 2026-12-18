-- Prove2me | Definitions.hex_1e.hex_b7.Def_DoubleDiagonal_Market
-- name    : DoubleDiagonal_Market
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:35.996492+00:00
-- url     : https://prove2.me/theorems/1eb77918-f90d-5c03-8d44-89e2ffae6a93
-- title:
--   Mean field market model: choice probabilities, steady states, booking rates
-- statement:
--   The mean field market of §3 with finitely many customer types $i$ and listing types $j$: listing masses $\rho_j$, customer weights $\phi_i$, arrival rate $\mu$, turnover rates $\tau_j$, matching propensities $P_{ij}$ and outside options $\epsilon_i$. `WellFormed` collects the standing conditions ($\rho,\phi \ge 0$ with $\sum_j\rho_j=\sum_i\phi_i=1$, $\mu\ge0$, $\tau\ge0$, $P\ge0$, $\epsilon_i>0$). The choice probability is $\pi_{ij}(s)=P_{ij}s_j/(\epsilon_i+\sum_k P_{ik}s_k)$ (1); a steady state is a physical state $0\le s_j\le\rho_j$ with zero net flow $(\rho_j-s_j)\tau_j=\mu\sum_i\phi_i\pi_{ij}(s)$ (4); the booking rates are $Q_j=\mu\sum_i\phi_i\pi_{ij}(s)$ and $Q=\sum_jQ_j$ (5). `withPropensity` replaces $P$ by another matrix.
-- source:
--   arXiv:2610.41294v1, Sections 3.1-3.4, equations (1)-(5), pp. 3-5 (PDF 3-5)

import Mathlib

/-!
# The mean field market model (Chawla–Syrgkanis, §3.1–§3.4)

arXiv:2610.41294v1, Section 3, pp. 3–5.  `n` customer types are a finite type `ι`, `m` listing
types a finite type `κ`.  The data are the listing masses `ρ_j`, customer type weights `φ_i`,
arrival rate `μ`, turnover rates `τ_j`, matching propensities `P_ij` and outside options `ε_i`
(here `outside i`; the paper's `ε_i` is unrelated to the treatment size `ε` of §7).
-/

namespace DoubleDiagonal

open scoped BigOperators

/-- The primitives of the mean field market of §3.1 (p. 4): listing masses `ρ`, customer type
weights `φ`, customer arrival rate `μ`, listing turnover rates `τ`, matching propensities `P`
(rows: customer types, columns: listing types) and customer outside options `outside` (the
paper's `ε_i`).  The paper's standing conditions are collected in `MeanFieldMarket.WellFormed`. -/
structure MeanFieldMarket (ι κ : Type*) where
  /-- mass `ρ_j` of listings of type `j` -/
  ρ : κ → ℝ
  /-- weight `φ_i` of customer type `i` -/
  φ : ι → ℝ
  /-- customer arrival rate `μ` -/
  μ : ℝ
  /-- turnover rate `τ_j` of occupied listings of type `j` -/
  τ : κ → ℝ
  /-- matching propensity `P_ij` -/
  P : ι → κ → ℝ
  /-- outside option `ε_i` of customer type `i` -/
  outside : ι → ℝ

namespace MeanFieldMarket

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The standing conditions of §3.1 (p. 4): `ρ` and `φ` are distributions (nonnegative,
summing to one), the arrival rate and the turnover rates are nonnegative, `P_ij ≥ 0` and
`ε_i > 0`. -/
def WellFormed (M : MeanFieldMarket ι κ) : Prop :=
  (∀ j, 0 ≤ M.ρ j) ∧ (∑ j, M.ρ j = 1) ∧ (∀ i, 0 ≤ M.φ i) ∧ (∑ i, M.φ i = 1) ∧
    0 ≤ M.μ ∧ (∀ j, 0 ≤ M.τ j) ∧ (∀ i j, 0 ≤ M.P i j) ∧ ∀ i, 0 < M.outside i

/-- The choice probability (1), p. 4:
`π_ij(s) = P_ij s_j / (ε_i + Σ_k P_ik s_k)`. -/
noncomputable def choiceProb (M : MeanFieldMarket ι κ) (s : κ → ℝ) (i : ι) (j : κ) : ℝ :=
  M.P i j * s j / (M.outside i + ∑ k, M.P i k * s k)

/-- A steady state of the dynamics (3), characterized by zero net flow (4), p. 4:
`(ρ_j − s_j) τ_j = μ Σ_i φ_i π_ij(s)` for every listing type `j`, for a physical state
`0 ≤ s_j ≤ ρ_j` (available listings of type `j` are a part of the mass `ρ_j`). -/
def IsSteadyState (M : MeanFieldMarket ι κ) (s : κ → ℝ) : Prop :=
  (∀ j, 0 ≤ s j ∧ s j ≤ M.ρ j) ∧
    ∀ j, (M.ρ j - s j) * M.τ j = M.μ * ∑ i, M.φ i * M.choiceProb s i j

/-- The booking rate of listing type `j` at state `s`, (5), p. 5:
`Q_j = μ Σ_i φ_i π_ij(s)`. -/
noncomputable def bookingRateOf (M : MeanFieldMarket ι κ) (s : κ → ℝ) (j : κ) : ℝ :=
  M.μ * ∑ i, M.φ i * M.choiceProb s i j

/-- The platform booking rate at state `s`, (5), p. 5: `Q = Σ_j Q_j`. -/
noncomputable def bookingRate (M : MeanFieldMarket ι κ) (s : κ → ℝ) : ℝ :=
  ∑ j, M.bookingRateOf s j

/-- The same market with the propensity matrix `P` replaced by `P'` (an intervention, §3.4). -/
def withPropensity (M : MeanFieldMarket ι κ) (P' : ι → κ → ℝ) : MeanFieldMarket ι κ :=
  { M with P := P' }

end MeanFieldMarket

end DoubleDiagonal


