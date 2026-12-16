-- Prove2me | Definitions.hex_9a.hex_e5.Def_Chemotaxis_Paper2_IntervalDomainPaperWeightedGradientMstar
-- name    : Chemotaxis_Paper2_IntervalDomainPaperWeightedGradientMstar
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:58.533472+00:00
-- url     : https://prove2.me/theorems/9ae51371-6dc1-5203-bae3-3a2746330555
-- title:
--   Young coefficient and logarithmic gradient constant
-- statement:
--   For the elliptic parameters $\mu$ and $\nu$ and exponent $q$, set $q'=q/(q-1)$ and $s=((\mu/2)q')^{1/q'}$. The explicit Young coefficient $C_q$ and the associated one-dimensional logarithmic gradient constant $M_q$ are defined by
--   $$
--   C_q=\frac{1}{q}\left(\frac{\nu}{s}\right)^q,\qquad M_q=\mu^q\frac{2C_q}{\mu}.
--   $$
--
--   The first coefficient is used in the elliptic $L^q$ estimate. The second records the coefficient obtained from the one-dimensional logarithmic gradient estimate before enlargement to the constant used in the paper.
-- source:
--   Chemotaxis/Paper2/IntervalDomainPaperWeightedGradientMstar.lean, lines 26-106, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar
open Chemotaxis.Paper2
/-- The explicit Young coefficient used to bound the elliptic `L^q` norm.
It is deliberately exposed, unlike the earlier choice-based coefficient. -/
def paperEllipticSourceYoungConstant (p : CM2Params) (q : ℝ) : ℝ :=
  let pH : ℝ := q / (q - 1)
  let scale : ℝ := ((p.μ / 2) * pH) ^ (1 / pH)
  (p.ν / scale) ^ q / q
/-- The stronger one-dimensional log-gradient route yields this coefficient
before it is enlarged to the literal paper constant (1.18). -/
def intervalLogGradientMstar (p : CM2Params) (q : ℝ) : ℝ :=
  p.μ ^ q * (2 * paperEllipticSourceYoungConstant p q / p.μ)
end Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar
end
end


