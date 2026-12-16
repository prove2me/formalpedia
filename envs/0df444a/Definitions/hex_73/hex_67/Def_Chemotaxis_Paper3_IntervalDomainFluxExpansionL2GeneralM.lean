-- Prove2me | Definitions.hex_73.hex_67.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionL2GeneralM
-- name    : Chemotaxis_Paper3_IntervalDomainFluxExpansionL2GeneralM
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:10:06.227461+00:00
-- url     : https://prove2.me/theorems/7367e81b-3c01-5c9e-8857-fd5f6f0b0d0e
-- title:
--   Uniform flux constant for a general density power
-- statement:
--   This definition introduces a trajectory-independent $L^2$ flux constant for the chemotactic density factor $u^m$. It uses the fixed ceiling $U$ for $u^m$ on the positive strip about $u_*$, the sensitivity $q_*$ at $v_*$, and the common signal constant $C$ through the quantities
--   $$
--   U=1+\left(\frac{3u_*}{2}\right)^m,\qquad C_q=2\beta C.
--   $$
--
--   Its role is to retain the flux estimate for $m=1$ with the density ceiling replaced by the corresponding fixed ceiling for $u^m$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainFluxExpansionL2GeneralM.lean, lines 16-29, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_cf.hex_10.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionPowerBoundsGeneralM
import Definitions.hex_24.hex_b8.Def_Chemotaxis_Paper3_IntervalDomainLocalNemytskiiBounds
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The trajectory-independent Route-A flux constant for the faithful
general-`m` power.  The only change from the `m = 1` expression is the fixed
positive-strip ceiling for `u ^ m`. -/
def paper3FluxExpansionL2ConstantGeneralM
    (p : CM2Params) (uStar vStar C : ℝ) : ℝ :=
  let U := paper3FluxExpansionPowerCeiling p uStar
  let qStar := paper3SensitivityFactor p.β vStar
  let Cq := 2 * p.β * C
  let K0 := |qStar| * C + |qStar| * C +
    Cq * (2 * C) + U * Cq * (2 * C)
  Real.sqrt 2 *
    (Real.sqrt 2 *
      (Real.sqrt 2 * (K0 + |qStar| * C) + U * |qStar| * C) +
        U * Cq * (2 * C))
end
end Chemotaxis.Paper3
end


