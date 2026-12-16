-- Prove2me | Definitions.hex_52.hex_bb.Def_Chemotaxis_Paper2_IntervalDomainMSlowLpBound
-- name    : Chemotaxis_Paper2_IntervalDomainMSlowLpBound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:08.59577+00:00
-- url     : https://prove2.me/theorems/52bbf2d9-4323-57ad-a01f-8613282e4968
-- title:
--   Coefficients of a finite exponent-doubling descent for power-moment estimates
-- statement:
--   Let $m,\mu>0$, $\beta\ge0$ and $\chi_0\in\mathbb R$ be parameters of the chemotaxis system, let $q$ be a real power exponent and let $N\in\mathbb N$ be the number of descent steps. Write $\Theta(b)=b^b(1+b)^{-(1+b)}$. For a starting exponent $r_0$, an increment $\varepsilon$ and a starting coefficient $C_0$, the descent uses the exponents $r_k=q+2^k(r_0-q)$, the coefficients
--   $$
--   C_{k+1}=\frac{\bigl(C_k\,r_k/\beta\bigr)^2}{4\varepsilon},
--   $$
--   and the accumulated lower-order coefficients $A_0=0$, $A_{k+1}=A_k+C_k\,\mu\,\Theta(\beta-1)/\beta$.
--
--   The bundle defines the specific choices
--   $$
--   \varepsilon=\frac{q-1}{N+2},\qquad r_0=q+2(m-1),\qquad C_{\mathrm{ini}}=|\chi_0|\,(q-1),\qquad C_Y=\frac{C_{\mathrm{ini}}^2}{4\varepsilon},
--   $$
--   namely the descent increment, the first exponent, the initial coefficient and the Young-inequality coefficient. With $C_0=C_Y$ and these values of $r_0$ and $\varepsilon$, it defines the terminal coefficient $C_N$, the accumulated coefficient $A_N$ after $N$ steps, and the closed coefficient
--   $$
--   A_N+\mu\,C_N .
--   $$
--   No auxiliary facts are stated.
--
--   These constants fix the bookkeeping of a finite descent in which the exponent moves by $r\mapsto2r-q$ at each step. The closed coefficient combines the lower-order contributions accumulated along the $N$ steps with the terminal coefficient weighted by $\mu$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMSlowLpBound.lean, lines 107-132, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ff.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainMFiniteDescent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
def slowDescentEps (pExp : ℝ) (steps : ℕ) : ℝ :=
  (pExp - 1) / ((steps : ℝ) + 2)
def slowDescentFirstExponent (p : CM2Params) (pExp : ℝ) : ℝ :=
  pExp + 2 * (p.m - 1)
def slowDescentInitialCoeff (p : CM2Params) (pExp : ℝ) : ℝ :=
  |p.χ₀| * (pExp - 1)
def slowDescentYoungCoeff (p : CM2Params) (pExp : ℝ) (steps : ℕ) : ℝ :=
  slowDescentInitialCoeff p pExp ^ 2 / (4 * slowDescentEps pExp steps)
def slowDescentTerminalCoeff
    (p : CM2Params) (pExp : ℝ) (steps : ℕ) : ℝ :=
  iteratedDescentCoeff p pExp (slowDescentFirstExponent p pExp)
    (slowDescentEps pExp steps) (slowDescentYoungCoeff p pExp steps) steps
def slowDescentAccumulatedCoeff
    (p : CM2Params) (pExp : ℝ) (steps : ℕ) : ℝ :=
  accumulatedDescentLower p pExp (slowDescentFirstExponent p pExp)
    (slowDescentEps pExp steps) (slowDescentYoungCoeff p pExp steps) steps
def slowDescentClosedCoeff
    (p : CM2Params) (pExp : ℝ) (steps : ℕ) : ℝ :=
  slowDescentAccumulatedCoeff p pExp steps +
    slowDescentTerminalCoeff p pExp steps * p.μ
end Chemotaxis.Paper2.IntervalDomainM
end
end


