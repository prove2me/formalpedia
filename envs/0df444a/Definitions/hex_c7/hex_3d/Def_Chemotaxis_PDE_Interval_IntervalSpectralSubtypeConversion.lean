-- Prove2me | Definitions.hex_c7.hex_3d.Def_Chemotaxis_PDE_Interval_IntervalSpectralSubtypeConversion
-- name    : Chemotaxis_PDE_Interval_IntervalSpectralSubtypeConversion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:20:50.132045+00:00
-- url     : https://prove2.me/theorems/c73d1b5a-1b47-57c1-8764-9c9bfa9aef0d
-- title:
--   Closed-interval Neumann heat semigroup representation
-- statement:
--   For data $f$ continuous on $[0,1]$ in its relative topology, the interval heat semigroup with homogeneous Neumann boundary conditions agrees at positive times with the cosine heat evolution throughout the closed interval. With $S(t)$ denoting the Neumann heat semigroup and $\widehat f_n$ the cosine coefficients, this equality reads
--   $$
--   (S(t)f)(x)=\sum_{n\ge0}e^{-t(n\pi)^2}\widehat f_n\cos(n\pi x)\qquad(t>0,\ x\in[0,1]).
--   $$
--
--   The identity connects the semigroup and spectral descriptions at every point of the interval, including both endpoints, without requiring continuity of the zero extension to $\mathbb R$.
-- source:
--   Chemotaxis/PDE/Interval/IntervalSpectralSubtypeConversion.lean, lines 42-71, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_d3.Def_Chemotaxis_PDE_Interval_FullKernelCosineExpansion
import Definitions.hex_a8.hex_53.Def_Chemotaxis_PDE_Interval_IntervalDomainContinuousExtension
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs)
noncomputable section
namespace Chemotaxis.IntervalSpectralSubtypeConversion
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
open Chemotaxis.FullKernelCosineExpansion (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc) in
/-- **Closed-interval spectral identity from subtype continuity.**
Same conclusion as
`intervalFullSemigroupOperator_eq_cosineHeatValue_Icc`, with the (false for
positive data) hypothesis `Continuous (intervalDomainLift f)` replaced by the
paper-faithful `Continuous f` on the subtype.  Routed through the constant
extension, which agrees with the lift on `[0,1]` — the only region the
semigroup operator and the cosine coefficients see. -/
theorem intervalFullSemigroupOperator_eq_cosineHeatValue_Icc_of_subtypeCont
    {t : ℝ} (ht : 0 < t) {f : intervalDomainPoint → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ n, |cosineCoeffs (intervalDomainLift f) n| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalFullSemigroupOperator t (intervalDomainLift f) x =
      unitIntervalCosineHeatValue t (cosineCoeffs (intervalDomainLift f)) x := by
  have hcoef : cosineCoeffs (intervalDomainConstExtend f)
      = cosineCoeffs (intervalDomainLift f) :=
    funext (cosineCoeffs_constExtend_eq_lift f)
  have hM' : ∀ n, |cosineCoeffs (intervalDomainConstExtend f) n| ≤ M := by
    intro n
    rw [cosineCoeffs_constExtend_eq_lift f n]
    exact hM n
  calc intervalFullSemigroupOperator t (intervalDomainLift f) x
      = intervalFullSemigroupOperator t (intervalDomainConstExtend f) x :=
        semigroupOperator_constExtend_eq_lift.symm
    _ = unitIntervalCosineHeatValue t (cosineCoeffs (intervalDomainConstExtend f)) x :=
        intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
          ht (constExtend_continuous hf) hM' hx
    _ = unitIntervalCosineHeatValue t (cosineCoeffs (intervalDomainLift f)) x := by
        rw [hcoef]
end Chemotaxis.IntervalSpectralSubtypeConversion
end
end


