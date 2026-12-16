-- Prove2me | Definitions.hex_e5.hex_1a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceLogistic
-- name    : Chemotaxis_Paper3_IntervalDomainPersistenceLogistic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:17.639762+00:00
-- url     : https://prove2.me/theorems/e51a2b1d-ee7f-5b63-976c-a1d9d2c27c0a
-- title:
--   Candidate Lower Population Bounds in the Logistic Regimes
-- statement:
--   For the logistic parameters $a,b,\alpha$, diffusion exponent $m$, sensitivity amplitude $\chi_0$, signal decay rate $\mu$, and sensitivity factor $\vartheta(\beta-1)$, define
--   $$
--   \left(\frac{a-\chi_0\mu\vartheta(\beta-1)}{b}\right)^{1/\alpha},\qquad
--   \left(\min\left\{1,\frac{a}{b+\chi_0\mu\vartheta(\beta-1)}\right\}\right)^{\max\{1/(m-1),\,1/\alpha\}}.
--   $$
--
--   These quantities specify the proposed lower levels for the population in two logistic persistence regimes. The definitions do not assert that a solution attains either bound.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceLogistic.lean, lines 16-21, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper3
noncomputable section
def theorem21Part2LowerU (p : CM2Params) : ℝ :=
  ((p.a - p.χ₀ * p.μ * Theta_beta (p.β - 1)) / p.b) ^ (1 / p.α)
def theorem21Part3LowerU (p : CM2Params) : ℝ :=
  min 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1))) ^
    max (1 / (p.m - 1)) (1 / p.α)
end
end Chemotaxis.Paper3
end


