-- Prove2me | Definitions.hex_8d.hex_ce.Def_Chemotaxis_Paper2_IntervalDivergenceModeIdentity
-- name    : Chemotaxis_Paper2_IntervalDivergenceModeIdentity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:27.657081+00:00
-- url     : https://prove2.me/theorems/8dce0b91-b0e4-551b-9e2f-1e6c3716bfab
-- title:
--   Sine coefficients and derivatives of cosine modes
-- statement:
--   For $f\colon\mathbb R\to\mathbb R$, define the zeroth sine coefficient to be zero and normalize every positive mode by
--   $$
--   b_n(f)=2\int_0^1\sin(n\pi x)f(x)\,dx\qquad(n\ge1).
--   $$
--   The auxiliary differentiation identity gives the ordinary derivative of $x\mapsto\cos(k\pi x)$ as $-k\pi\sin(k\pi x)$ at every $x\in\mathbb R$ and for every integer $k\ge0$.
--
--   The normalization and derivative identify the sine pairing that arises when a spatial divergence is tested against a Neumann cosine mode.
-- source:
--   Chemotaxis/Paper2/IntervalDivergenceModeIdentity.lean, lines 55-88, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper2.IntervalDivergenceModeIdentity
open scoped Real
/-- Neumann **sine** coefficients matching the `cosineCoeffs` normalization: the
zeroth mode is `0` (`sin 0 = 0`) and each positive mode carries the factor `2`,
`sineCoeffs f n = 2·∫₀¹ sin(nπx)·f(x) dx`. -/
def sineCoeffs (f : ℝ → ℝ) : ℕ → ℝ :=
  fun n => if n = 0 then 0
    else 2 * ∫ x in (0 : ℝ)..1, Real.sin ((n : ℝ) * Real.pi * x) * f x
theorem sineCoeffs_pos {f : ℝ → ℝ} {n : ℕ} (hn : n ≠ 0) :
    sineCoeffs f n = 2 * ∫ x in (0 : ℝ)..1, Real.sin ((n : ℝ) * Real.pi * x) * f x := by
  simp [sineCoeffs, hn]
/-- `HasDerivAt (x ↦ cos(kπx)) (−kπ·sin(kπx)) x`. -/
theorem hasDerivAt_cos_kpi (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos ((k : ℝ) * Real.pi * y))
      (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * x)) x := by
  have hinner : HasDerivAt (fun y : ℝ => (k : ℝ) * Real.pi * y)
      ((k : ℝ) * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)
  have hcomp : HasDerivAt (fun y : ℝ => Real.cos ((k : ℝ) * Real.pi * y))
      (-Real.sin ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi)) x :=
    (Real.hasDerivAt_cos ((k : ℝ) * Real.pi * x)).comp x hinner
  convert hcomp using 1
  ring
end Chemotaxis.Paper2.IntervalDivergenceModeIdentity
end
end


