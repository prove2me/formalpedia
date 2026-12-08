-- Prove2me | Definitions.hex_1a.hex_13.Def_OneHalfDeFinetti_Optimality
-- name    : OneHalfDeFinetti_Optimality
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:43.361921+00:00
-- url     : https://prove2.me/theorems/1a138260-b906-5d9a-8321-614e3d259452
-- title:
--   The distance $D(\Psi,k)$ to $\mathcal P^k(\mathbb C^2)$ and the function $\varphi(\alpha)$ of Theorem II.10
-- statement:
--   - $\varphi(\alpha)=\frac1{2\sqrt{2\pi}}\int_{\mathbb R}\big|1-(1-\alpha)^{1/2}e^{\alpha u^2/2}\big|e^{-u^2/2}\,du$ (Theorem II.10, p. 5).
--   - $D(\Psi,k)=\inf_{\tau\in\mathcal P^k(\mathbb C^2)}\tfrac12\|\operatorname{tr}_{n-k}|\Psi\rangle\langle\Psi|-\tau\|_1$, the distance of $\xi^k$ to $\mathcal P^k$ (first $k$ sites kept).
--
--   **Formalization Note** For $\alpha<1$ the integrand of $\varphi$ is integrable, so the Bochner integral is the genuine integral on the range $(0,1/2)$ where it is used. The infimum runs over the non-empty set $\mathcal P^k(\mathbb C^2)$ of a non-negative function, so it is the true infimum.
-- source:
--   arXiv:quant-ph/0602130v4, §II.C p. 5 (Theorem II.10)

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry

set_option autoImplicit false

open MeasureTheory

/-!
# The distance to `P^k(ℂ²)` and the function `φ(α)` of Theorem II.10

Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*,
arXiv:quant-ph/0602130v4, §II.C, p. 5 (Theorem II.10).
-/

noncomputable section

namespace OneHalfDeFinetti

/-- `φ(α) = (1/(2√(2π))) ∫_ℝ |1 − (1 − α)^{1/2} e^{αu²/2}| e^{−u²/2} du` (Theorem II.10, p. 5).

**Formalization Note** For `α < 1` the integrand is bounded by `(1 + e^{αu²/2}) e^{−u²/2}`, which is integrable, so the
Bochner integral is the genuine integral on the range `α ∈ (0, 1/2)` where Theorem II.10 uses it. -/
def phiDF (α : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (2 * Real.pi))) *
    ∫ u : ℝ, |1 - Real.sqrt (1 - α) * Real.exp (α * u ^ 2 / 2)| * Real.exp (-(u ^ 2) / 2)

/-- The distance `inf_{τ ∈ P^k(ℂ²)} ‖tr_{n−k}|Ψ⟩⟨Ψ| − τ‖` (half trace norm) of `ξ^k = tr_{n−k}|Ψ⟩⟨Ψ|` to `P^k(ℂ²)`
(Theorem II.10, p. 5), `P^k(ℂ²)` the published `tensorPowMix (Fin 2) k`.

**Formalization Note** The infimum is over the subtype `P^k(ℂ²)`, which is non-empty (it contains `σ^{⊗k}` for any
state `σ`), and the half trace norm is non-negative, so the real infimum is the true infimum. -/
def distPk {n : ℕ} (Ψ : (Fin n → Fin 2) → ℂ) (k : ℕ) : ℝ :=
  ⨅ τ : ArgmaxDeFinetti.Supplement.tensorPowMix (Fin 2) k,
    tdist (ArgmaxDeFinetti.Supplement.marginal k (ketbra Ψ)) (τ : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ)

end OneHalfDeFinetti


