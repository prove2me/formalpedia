-- Prove2me | Definitions.hex_23.hex_0f.Def_Chemotaxis_PDE_Interval_FractionalPowerSpace
-- name    : Chemotaxis_PDE_Interval_FractionalPowerSpace
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:25.860078+00:00
-- url     : https://prove2.me/theorems/230f2777-1644-56b2-b525-d4bad04ac122
-- title:
--   Fractional-power weights for an interval with Neumann boundary conditions
-- statement:
--   For an interval of length $L$, the definitions introduce the Neumann eigenvalue, the shifted fractional-power weight of order $\sigma$, and the associated energy summand for a complex sequence $a$. The formulas are parameterized by real $L,\sigma$ and $n\in\mathbb N$.
--   $$
--   \lambda_n=\left(\frac{n\pi}{L}\right)^2,\qquad w_{\sigma,n}=(1+\lambda_n)^{2\sigma},\qquad E_\sigma(n)=w_{\sigma,n}|a_n|^2.
--   $$
--   The reciprocal weights are $w_{\sigma,n}^{-1}$ and $\lambda_n w_{\sigma,n}^{-1}$, the latter corresponding to one spatial derivative. The auxiliary facts give $\lambda_n\ge0$, $1+\lambda_n>0$, $w_{\sigma,n}>0$, and $E_\sigma(n)\ge0$.
--
--   The energy summands specify the weighted square-summability condition for the fractional-power coefficient space. The reciprocal weights are the quantities used to formulate summability criteria for spatial continuity and for control of one spatial derivative.
-- source:
--   Chemotaxis/PDE/Interval/FractionalPowerSpace.lean, lines 28-70, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.PDE.FractionalPower
/-- Neumann eigenvalue `λₙ = (nπ/L)^2` for the interval of length `L`. -/
def neumannEigenvalue (L : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * Real.pi / L) ^ 2
/-- Shifted fractional-power weight `(1 + λₙ)^(2σ)`. -/
def fractionalPowerWeight (L sigma : ℝ) (n : ℕ) : ℝ :=
  (1 + neumannEigenvalue L n) ^ (2 * sigma)
/-- The weighted coefficient energy summand defining `X^σ`. -/
def fractionalPowerEnergyTerm (L sigma : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  fractionalPowerWeight L sigma n * ‖a n‖ ^ 2
/-- Reciprocal shifted spectral weight.  Summability of this trace is the
one-dimensional input behind the `X^σ ↪ C⁰` embedding. -/
def reciprocalFractionalPowerWeight (L sigma : ℝ) (n : ℕ) : ℝ :=
  (fractionalPowerWeight L sigma n)⁻¹
/-- Reciprocal trace weight for one spatial derivative:
`λₙ (1 + λₙ)^(-2σ)`. -/
def derivativeReciprocalFractionalPowerWeight (L sigma : ℝ) (n : ℕ) : ℝ :=
  neumannEigenvalue L n * reciprocalFractionalPowerWeight L sigma n
theorem neumannEigenvalue_nonneg (L : ℝ) (n : ℕ) :
    0 ≤ neumannEigenvalue L n := by
  dsimp [neumannEigenvalue]
  positivity
theorem one_add_neumannEigenvalue_pos (L : ℝ) (n : ℕ) :
    0 < 1 + neumannEigenvalue L n := by
  have hlambda := neumannEigenvalue_nonneg L n
  linarith
theorem fractionalPowerWeight_pos (L sigma : ℝ) (n : ℕ) :
    0 < fractionalPowerWeight L sigma n := by
  dsimp [fractionalPowerWeight]
  exact Real.rpow_pos_of_pos (one_add_neumannEigenvalue_pos L n) _
theorem fractionalPowerEnergyTerm_nonneg
    (L sigma : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    0 ≤ fractionalPowerEnergyTerm L sigma a n := by
  exact mul_nonneg (fractionalPowerWeight_pos L sigma n).le (sq_nonneg _)
end Chemotaxis.PDE.FractionalPower
end
end


