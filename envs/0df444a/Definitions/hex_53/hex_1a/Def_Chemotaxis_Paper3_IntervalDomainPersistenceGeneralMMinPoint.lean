-- Prove2me | Definitions.hex_53.hex_1a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMMinPoint
-- name    : Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMMinPoint
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:16.44673+00:00
-- url     : https://prove2.me/theorems/531abdf7-c816-5a94-ac13-5cbd49cb616d
-- title:
--   Scalar Logistic Field with General Power-Law Chemotactic Loss
-- statement:
--   Define the chemotactic loss coefficient $\kappa=\chi_0\mu\,\vartheta_\beta(\beta-1)$, where $\vartheta_\beta$ is the prescribed factor in that coefficient. The bundle introduces the scalar field
--
--   $$
--   f_m(z)=az-bz^{1+\alpha}-\kappa z^m.
--   $$
--
--   This field gives the comparison term at a positive spatial minimum in the general-mobility model, with the chemotactic loss retaining its dependence on the mobility exponent.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceGeneralMMinPoint.lean, lines 27-34, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
namespace Chemotaxis.Paper3
noncomputable section
/-- The coefficient in the faithful general-`m` minimum equation. -/
def generalMChemLoss (p : CM2Params) : ℝ :=
  p.χ₀ * p.μ * Theta_beta (p.β - 1)
/-- Scalar vector field seen by a positive spatial minimum of the faithful
general-`m` equation. -/
def generalMLogisticRhs (p : CM2Params) (z : ℝ) : ℝ :=
  p.a * z - p.b * z ^ (1 + p.α) - generalMChemLoss p * z ^ p.m
end
end Chemotaxis.Paper3
end


