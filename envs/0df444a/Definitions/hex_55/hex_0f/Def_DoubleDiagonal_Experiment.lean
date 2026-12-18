-- Prove2me | Definitions.hex_55.hex_0f.Def_DoubleDiagonal_Experiment
-- name    : DoubleDiagonal_Experiment
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:24.940532+00:00
-- url     : https://prove2.me/theorems/550f193d-bc58-50b0-bc4f-c466f42e4f44
-- title:
--   Two-sided randomized experiment: doubled market and cohort booking rates
-- statement:
--   The two-sided randomized experiment of §4: customers are treated with probability $\alpha_C$, listings with probability $\alpha_L$. The experimental market has customer types $(i,d)$ and listing types $(j,z)$, $d,z\in\{0,1\}$ ($1$ = treatment), propensity $\tilde P_{ij}$ when $d=z=1$ and $P_{ij}$ otherwise (8), weights $\phi_{(i,d)}=\phi_i(1-\alpha_C)$ or $\phi_i\alpha_C$ (9), masses $\rho_{(j,z)}=\rho_j(1-\alpha_L)$ or $\rho_j\alpha_L$ (10), and the original $\mu$, $\tau_j$ and outside options. The cohort booking rate at an experimental state $s$ is $Q_{dz}=\mu\sum_i\phi_{(i,d)}\sum_j\pi_{(i,d),(j,z)}(s)$ (12).
-- source:
--   arXiv:2610.41294v1, Section 4, equations (8)-(12), pp. 5-6 (PDF 5-6)

import Mathlib
import Definitions.hex_1e.hex_b7.Def_DoubleDiagonal_Market

/-!
# Two-sided randomized experiment (Chawla–Syrgkanis, §4)

arXiv:2610.41294v1, Section 4, equations (8)–(12), pp. 5–6.  Cohort index `0` is control and
`1` is treatment, on both sides of the market.
-/

namespace DoubleDiagonal

open scoped BigOperators

namespace MeanFieldMarket

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Share of cohort `d` when units are treated with probability `α`: `α` for the treatment
cohort `d = 1`, `1 − α` for the control cohort `d = 0` ((9)–(10), p. 6). -/
def cohortShare (α : ℝ) (d : Fin 2) : ℝ :=
  if d = 1 then α else 1 - α

/-- The experimental market on doubled types (§4.1, (8)–(10), pp. 5–6): customer types
`(i, d)` and listing types `(j, z)`; the propensity is `P̃_ij` exactly for a treated customer
and a treated listing (`d = z = 1`) and `P_ij` otherwise (matrix (8)); `φ_(i,d)` and `ρ_(j,z)`
are scaled by the cohort shares (9)–(10); `μ`, `τ_j` and the outside option of `(i, d)` are
those of the original types. -/
def experimentMarket (M : MeanFieldMarket ι κ) (Ptilde : ι → κ → ℝ) (αC αL : ℝ) :
    MeanFieldMarket (ι × Fin 2) (κ × Fin 2) where
  ρ jz := M.ρ jz.1 * cohortShare αL jz.2
  φ id := M.φ id.1 * cohortShare αC id.2
  μ := M.μ
  τ jz := M.τ jz.1
  P id jz := if id.2 = 1 ∧ jz.2 = 1 then Ptilde id.1 jz.1 else M.P id.1 jz.1
  outside id := M.outside id.1

/-- The cohort booking rate (12), p. 6, from customer cohort `d` to listing cohort `z` at the
experimental state `s`: `Q_dz = μ Σ_i φ_(i,d) Σ_j π_(i,d),(j,z)(s)`. -/
noncomputable def cohortBookingRate (M : MeanFieldMarket ι κ) (Ptilde : ι → κ → ℝ) (αC αL : ℝ)
    (s : κ × Fin 2 → ℝ) (d z : Fin 2) : ℝ :=
  M.μ * ∑ i, (M.experimentMarket Ptilde αC αL).φ (i, d) *
    ∑ j, (M.experimentMarket Ptilde αC αL).choiceProb s (i, d) (j, z)

end MeanFieldMarket

end DoubleDiagonal


