-- Prove2me | Definitions.hex_cf.hex_10.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionPowerBoundsGeneralM
-- name    : Chemotaxis_Paper3_IntervalDomainFluxExpansionPowerBoundsGeneralM
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:57:23.923549+00:00
-- url     : https://prove2.me/theorems/cf104421-0acc-5f0b-b401-7fbe9cfefa86
-- title:
--   Power bounds on a positive density strip
-- statement:
--   These definitions fix a control factor $A_m$ and an absolute ceiling $U_m$ for the density power on the positive strip $[u_*/2,3u_*/2]$. With $L_m$ the Lipschitz bound for the power map on that strip, they are
--   $$
--   A_m=\max\{1,L_m\},\qquad U_m=1+\left(\frac{3u_*}{2}\right)^m.
--   $$
--
--   The factor $A_m$ controls both increments of $u^m$ and the chain-rule coefficient $mu^{m-1}$. The ceiling $U_m$ bounds the value of $u^m$ independently of the trajectory.
-- source:
--   Chemotaxis/Paper3/IntervalDomainFluxExpansionPowerBoundsGeneralM.lean, lines 14-21, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_bc.hex_29.Def_Chemotaxis_Paper2_IntervalPositiveFloorNonlinearLipschitz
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
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Set Real
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A fixed factor which controls both the value increment of `u ^ m` and
the chain-rule coefficient `m u^(m-1)` on the standard positive strip. -/
def paper3FluxExpansionPowerFactor (p : CM2Params) (uStar : ℝ) : ℝ :=
  max 1 (powerLip p.m (uStar / 2) (3 * uStar / 2))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A fixed absolute ceiling for `u ^ m` on the standard positive strip. -/
def paper3FluxExpansionPowerCeiling (p : CM2Params) (uStar : ℝ) : ℝ :=
  1 + (3 * uStar / 2) ^ p.m
end
end Chemotaxis.Paper3
end


