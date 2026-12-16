-- Prove2me | Definitions.hex_a3.hex_eb.Def_Chemotaxis_SlowChemotaxis_Contact
-- name    : Chemotaxis_SlowChemotaxis_Contact
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:30:32.004386+00:00
-- url     : https://prove2.me/theorems/a3eb5dee-07d4-5c8d-aed3-b379e63f699c
-- title:
--   Equation-prescribed second spatial derivative
-- statement:
--   For time-dependent profiles $u$ and $v$ on $[0,1]$, let $\widetilde u$ denote the real-line lift of $u$ and let $\mathcal D[u,v]$ denote the classical chemotactic flux divergence in physical coordinates. For real $t$ and $x$, define
--   $$
--   S(t,x)=\partial_t\widetilde u(t,x)-\widetilde u(t,x)\bigl(a-b\widetilde u(t,x)^\alpha\bigr)+\chi_0\mathcal D[u,v](t,x).
--   $$
--
--   This expression isolates the value prescribed for the second spatial derivative by the density equation. Its definition does not assert that the profiles satisfy that equation.
-- source:
--   Chemotaxis/SlowChemotaxis/Contact.lean, lines 36-41, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_c7.Def_Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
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
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
noncomputable section
namespace Chemotaxis.SlowChemotaxis
/-- The second space derivative that the equation prescribes. -/
def prescribedSecondDeriv (p : CM2Params)
    (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun r => intervalDomainLift (u r) x) t -
    intervalDomainLift (u t) x * (p.a - p.b * intervalDomainLift (u t) x ^ p.α) +
    p.χ₀ * classicalChemDivMPhysicalRep p u v t x
end Chemotaxis.SlowChemotaxis
end
end


