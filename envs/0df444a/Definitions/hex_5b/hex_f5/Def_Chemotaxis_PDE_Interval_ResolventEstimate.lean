-- Prove2me | Definitions.hex_5b.hex_f5.Def_Chemotaxis_PDE_Interval_ResolventEstimate
-- name    : Chemotaxis_PDE_Interval_ResolventEstimate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:24:36.669508+00:00
-- url     : https://prove2.me/theorems/5bf5a50d-022d-5aa3-9145-18ab9998b545
-- title:
--   Whole-line weight transfer and the shifted Neumann resolvent
-- statement:
--   The definitions introduce the whole-line weight-transfer constant for a logarithmic weight slope $k<c$, the energy and norm of complex cosine coefficients, and the shifted Neumann eigenvalues and diagonal resolvent coefficients on the unit interval. For real $\omega$, complex $z$, and $n\in\mathbb N$, these quantities are
--   $$
--   C_{c,k}=\frac{2}{c-k},\qquad E(a)=\sum_{j=0}^{\infty}|a_j|^2,\qquad N(a)=\sqrt{E(a)},\qquad \mu_n=(n\pi)^2+\omega,\qquad (R_za)_n=(z+\mu_n)^{-1}a_n.
--   $$
--   The auxiliary facts give $(n\pi)^2\ge0$ for every $n$ and $\mu_n\ge0$ for every $n$ when $\omega\ge0$.
--
--   The scalar constant is used for weight transfer on the whole line. The energy and norm quantify coefficient size, while the diagonal coefficients describe the resolvent of $-\Delta_N+\omega$ with spectral parameter $z$ and homogeneous Neumann conditions.
-- source:
--   Chemotaxis/PDE/Interval/ResolventEstimate.lean, lines 35-96, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.PDE.ResolventEstimate
open MeasureTheory Chemotaxis.Paper3
/-- The weight-transfer constant for a log-weight slope `k < c`. -/
def wholeLineResolventWeightConstant (c k : ℝ) : ℝ :=
  2 / (c - k)
/-- Coefficient `ℓ²` energy for Neumann-cosine coefficients. -/
def coeffL2Energy (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ ^ 2
/-- Coefficient `ℓ²` norm induced by `coeffL2Energy`. -/
def coeffL2Norm (a : ℕ → ℂ) : ℝ :=
  Real.sqrt (coeffL2Energy a)
/-- The shifted Neumann eigenvalue for `-Δ_N + ω` on the unit interval. -/
def shiftedNeumannEigenvalue (ω : ℝ) (n : ℕ) : ℝ :=
  unitIntervalNeumannSpectrum.eigenvalue n + ω
/-- The diagonal coefficient resolvent for `λ + (-Δ_N + ω)`. -/
def shiftedNeumannResolventCoeff (ω : ℝ) (z : ℂ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (z + (shiftedNeumannEigenvalue ω n : ℂ))⁻¹ * a n
lemma unitIntervalNeumannSpectrum_eigenvalue_nonneg (n : ℕ) :
    0 ≤ unitIntervalNeumannSpectrum.eigenvalue n :=
  unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n
lemma shiftedNeumannEigenvalue_nonneg {ω : ℝ} (hω : 0 ≤ ω) (n : ℕ) :
    0 ≤ shiftedNeumannEigenvalue ω n := by
  unfold shiftedNeumannEigenvalue
  exact add_nonneg (unitIntervalNeumannSpectrum_eigenvalue_nonneg n) hω
end Chemotaxis.PDE.ResolventEstimate
end
end


