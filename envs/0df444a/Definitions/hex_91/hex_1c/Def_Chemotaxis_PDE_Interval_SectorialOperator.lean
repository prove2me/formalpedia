-- Prove2me | Definitions.hex_91.hex_1c.Def_Chemotaxis_PDE_Interval_SectorialOperator
-- name    : Chemotaxis_PDE_Interval_SectorialOperator
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:24:37.819111+00:00
-- url     : https://prove2.me/theorems/911cf577-99a6-55aa-9e70-ed3170465780
-- title:
--   Diagonal evolution and spectral gap conditions for the Neumann linearization
-- statement:
--   For complex coefficient sequences, the definitions introduce the energy $E(a)=\sum_{n=0}^{\infty}|a_n|^2$ and its square root as the coefficient norm. Separate auxiliary facts assert that both quantities are nonnegative. Given any real growth sequence $(g_n)_{n\in\mathbb N}$, the diagonal evolution at real time $t$ is
--   $$
--   (T(t)a)_n=e^{tg_n}a_n.
--   $$
--   For the chemotaxis parameters $p$ and real equilibrium values $u_*$ and $v_*$, the growth rate $g_n$ on the unit interval is the scalar linearized growth function evaluated at the homogeneous Neumann eigenvalue $(n\pi)^2$.
--
--   A full spectral upper bound $\omega$ requires $g_n\le\omega$ for every $n\in\mathbb N$. A full gap of rate $\rho$ requires $\rho>0$ and $g_n\le-\rho$ for every $n\in\mathbb N$. The mass-constrained upper bound and gap impose the same respective conditions only for every $n\ne0$, leaving the constant mode unrestricted.
-- source:
--   Chemotaxis/PDE/Interval/SectorialOperator.lean, lines 37-123, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory
open scoped ENNReal lp
noncomputable section
namespace Chemotaxis.PDE.SectorialOperator
open Chemotaxis.Paper3
/-- Unweighted coefficient `ℓ²` energy. -/
def coeffL2Energy (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ ^ 2
/-- Coefficient energy is nonnegative. -/
theorem coeffL2Energy_nonneg (a : ℕ → ℂ) :
    0 ≤ coeffL2Energy a := by
  exact tsum_nonneg fun n => sq_nonneg _
/-- Coefficient `ℓ²` norm induced by `coeffL2Energy`. -/
def coeffL2Norm (a : ℕ → ℂ) : ℝ :=
  Real.sqrt (coeffL2Energy a)
/-- Coefficient `ℓ²` norm is nonnegative. -/
theorem coeffL2Norm_nonneg (a : ℕ → ℂ) :
    0 ≤ coeffL2Norm a := by
  exact Real.sqrt_nonneg _
/-- Diagonal semigroup multiplier `exp(t g_n)` on coefficients. -/
def diagonalSemigroupCoeff
    (growth : ℕ → ℝ) (t : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.exp (t * growth n) : ℂ) * a n
/-- The scalar growth rate of the Paper3 linearized Neumann mode. -/
def unitIntervalLinearizedGrowth
    (p : CM2Params) (uStar vStar : ℝ) (n : ℕ) : ℝ :=
  sigma p uStar vStar (unitIntervalNeumannSpectrum.eigenvalue n)
/-- Full spectral upper bound for the unit-interval linearized operator. -/
def UnitIntervalLinearSpectralBound
    (p : CM2Params) (uStar vStar omega : ℝ) : Prop :=
  ∀ n : ℕ, unitIntervalLinearizedGrowth p uStar vStar n ≤ omega
/-- Full spectral gap for the unit-interval linearized operator. -/
def UnitIntervalLinearSpectralGap
    (p : CM2Params) (uStar vStar rate : ℝ) : Prop :=
  0 < rate ∧ UnitIntervalLinearSpectralBound p uStar vStar (-rate)
/-- Nonzero-mode spectral upper bound for the mass-constrained interval
linearization.  This is the right linear package for the minimal branch, where
the constant mode is neutral. -/
def UnitIntervalLinearMassSpectralBound
    (p : CM2Params) (uStar vStar omega : ℝ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → unitIntervalLinearizedGrowth p uStar vStar n ≤ omega
/-- Nonzero-mode spectral gap for the mass-constrained interval linearization. -/
def UnitIntervalLinearMassSpectralGap
    (p : CM2Params) (uStar vStar rate : ℝ) : Prop :=
  0 < rate ∧ UnitIntervalLinearMassSpectralBound p uStar vStar (-rate)
end Chemotaxis.PDE.SectorialOperator
end
end


