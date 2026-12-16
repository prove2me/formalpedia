-- Prove2me | Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
-- name    : Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:20.393346+00:00
-- url     : https://prove2.me/theorems/e36b1948-0c93-5cfa-92fe-e94ce1a2ca23
-- title:
--   Right-Neighbourhood Comparison and the Spatial Infimum
-- statement:
--   For a density $u$ on $[0,1]$, define its spatial infimum trajectory by $z_u(t)=\inf_{x\in[0,1]}u(t,x)$. Separately, for real-valued functions $z,f$ on $\mathbb R$ and a set of times $I\subseteq\mathbb R$, define the right-neighbourhood comparison condition by
--
--   $$
--   \forall t\in I,\ \forall r\in\mathbb R,\quad -f(z(t))<r\ \Longrightarrow\ \forall\varepsilon>0\ \exists s\in(t,t+\varepsilon),\quad \frac{z(t)-z(s)}{s-t}<r.
--   $$
--
--   These definitions specify the scalar trajectory and the precise one-sided increment test used in the spatial minimum comparison.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceDiniCriterion.lean, lines 14-27, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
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
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
/-- Lower-right Dini lower estimate, written in the same right-neighbourhood
form as the existing Hamilton minimum machinery.

`RightLowerDiniGE z f I` means that the lower right Dini derivative of `z` is
at least `f (z t)` at every `t ∈ I`. -/
def RightLowerDiniGE (z f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ r : ℝ, -f (z t) < r →
    ∃ᶠ s in nhdsWithin t (Set.Ioi t),
      (s - t)⁻¹ * (z t - z s) < r
/-- Spatial minimum trajectory of the interval-domain `u` component. -/
def intervalDomainSpatialMin
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  sInf (Set.range (u t))
end
end Chemotaxis.Paper3
end


