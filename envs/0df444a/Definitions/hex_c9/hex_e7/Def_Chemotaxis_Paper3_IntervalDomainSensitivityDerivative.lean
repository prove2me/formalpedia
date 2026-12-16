-- Prove2me | Definitions.hex_c9.hex_e7.Def_Chemotaxis_Paper3_IntervalDomainSensitivityDerivative
-- name    : Chemotaxis_Paper3_IntervalDomainSensitivityDerivative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:49.666612+00:00
-- url     : https://prove2.me/theorems/c9e77e17-93a8-501d-95bf-5492514accdb
-- title:
--   Derivative of the signal-dependent sensitivity
-- statement:
--   This bundle defines the derivative value for the sensitivity $q(v)=(1+v)^{-\beta}$ and gives the corresponding chain-rule identity. For real $\beta,x,v,v_x$ and $V\colon\mathbb R\to\mathbb R$, assume that $V$ is differentiable at $x$ with $V'(x)=v_x$, that $1+v>0$, and that $V(x)=v$. Then
--   $$
--   (q\circ V)'(x)=-\beta(1+v)^{-\beta-1}v_x.
--   $$
--
--   The identity supplies the exact spatial derivative of the sensitivity factor when differentiating a chemotactic flux.
-- source:
--   Chemotaxis/Paper3/IntervalDomainSensitivityDerivative.lean, lines 11-27, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
namespace Chemotaxis.Paper3
open Real
noncomputable section
def paper3SensitivityDerivativeValue (beta v vx : ℝ) : ℝ :=
  -beta * (1 + v) ^ (-beta - 1) * vx
theorem paper3SensitivityFactor_comp_hasDerivAt
    {beta x v vx : ℝ} {V : ℝ → ℝ}
    (hV : HasDerivAt V vx x) (hbase : 0 < 1 + v) (hv : V x = v) :
    HasDerivAt (fun y => paper3SensitivityFactor beta (V y))
      (paper3SensitivityDerivativeValue beta v vx) x := by
  have hbase' : 0 < 1 + V x := by simpa [hv] using hbase
  have hpow := Real.hasDerivAt_rpow_const
    (x := 1 + V x) (p := -beta) (Or.inl hbase'.ne')
  have hinner : HasDerivAt (fun y => 1 + V y) vx x := by
    convert (hasDerivAt_const x (1 : ℝ)).add hV using 1 <;> (try rfl)
    simp
  have hcomp := hpow.comp x hinner
  simpa [paper3SensitivityFactor, paper3SensitivityDerivativeValue, hv,
    Function.comp_def] using hcomp
end
end Chemotaxis.Paper3
end


