-- Prove2me | Definitions.hex_c8.hex_d3.Def_StratMisrep_objN
-- name    : StratMisrep_objN
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:02.544401+00:00
-- url     : https://prove2.me/theorems/c8d32ea8-dddc-59ce-94f4-007853e5d0b8
-- title:
--   The principal's objective $\mathrm{Obj}_\alpha(\mathbf Q,\mathbf U)$ (1)
-- statement:
--   For $\alpha \in [0,1]$ the principal's objective is
--   $$\mathrm{Obj}_\alpha(\mathbf Q, \mathbf U) = E_\theta\Big[\alpha \sum_i \theta_i Q_i(\theta_i) + (1-\alpha) \sum_i U_i(\theta_i)\Big].$$
--
--   **Formalization Note** Each $\theta_i \sim F$, so this is $\sum_i E_{\theta_i \sim F}[\alpha \theta_i Q_i(\theta_i) + (1-\alpha) U_i(\theta_i)]$.
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, equation (1), p. 9

import Mathlib
import Definitions.hex_61.hex_0e.Def_CHMSPricing_SpmMatroid_ValueDist

namespace StratMisrep

open MeasureTheory

/-- The principal's **objective** `Obj_α(𝐐, 𝐔) = E_θ[α·Σᵢ θᵢ·Qᵢ(θᵢ) + (1 − α)·Σᵢ Uᵢ(θᵢ)]`
(arXiv:2603.04173v1, equation (1), p. 9), a weighted average of matching efficiency and the
agents' utilities, `α ∈ [0, 1]`.

**Formalization Note** Since each `θᵢ` is distributed as `F`, the expectation of the sum is the
sum over agents of `E_{θᵢ∼F}[α·θᵢ·Qᵢ(θᵢ) + (1 − α)·Uᵢ(θᵢ)]`, which is how it is written. -/
noncomputable def objN (D : CHMSPricing.SpmMatroid.ValueDist) (α : ℝ) {n : ℕ} (Q U : Fin n → ℝ → ℝ) : ℝ :=
  ∑ i, ∫ θ, (α * θ * Q i θ + (1 - α) * U i θ) ∂D.law

end StratMisrep


