-- Prove2me | Definitions.hex_6e.hex_74.Def_Chemotaxis_Paper2_IntervalChiNegCloseBaseSeed
-- name    : Chemotaxis_Paper2_IntervalChiNegCloseBaseSeed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:30:08.794913+00:00
-- url     : https://prove2.me/theorems/6e74c313-45c2-53b8-8493-4e6a3377b260
-- title:
--   Square summability of Neumann cosine coefficients
-- statement:
--   If $g$ is continuous on $[0,1]$ and $a_n(g)$ denotes its Neumann cosine coefficient of index $n$, then
--   $$
--   \sum_{n=0}^{\infty}|a_n(g)|^2<\infty.
--   $$
--
--   This auxiliary result supplies the unweighted square-summability hypothesis for the cosine coefficients of a continuous interval profile.
-- source:
--   Chemotaxis/Paper2/IntervalChiNegCloseBaseSeed.lean, lines 40-63, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f1.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyInequality
import Definitions.hex_64.hex_6d.Def_Chemotaxis_Paper2_IntervalHSigmaScale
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
noncomputable section
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift)
open Chemotaxis.HeatKernelGradientEstimates (unitIntervalNeumannCosineCoeff unitIntervalNeumannCosineCoeff_l2_bound)
open Chemotaxis.Paper2.HSigmaScale (MemHSigma memHSigma_zero)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.Paper2 (evenReflection_memLp_two_of_continuousOn)
open scoped Topology
namespace Chemotaxis.Paper2.ChiNegCloseBaseSeed
/-- **TASK 1 (generic) — cosine–Bessel base seed.**  Any function continuous on
`[0,1]` has `ℓ²` Neumann cosine coefficients, i.e. `MemHSigma 0 (cosineCoeffs g)`.

The integrability discharge mirrors `resolverSourceCoeff_re_sq_summable_of_
continuousOn` (with the bare `g` in place of `ν·u^γ`): `g ∈ C[0,1] ⟹ ↑g ∈ L²`,
so `unitIntervalNeumannCosineCoeff_l2_bound` gives `Summable (cosineCoeffs g)²`,
which is exactly `MemHSigma 0` by `memHSigma_zero`. -/
theorem memHSigma_zero_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    MemHSigma 0 (cosineCoeffs g) := by
  set f : ℝ → ℂ := fun x => ((g x : ℝ) : ℂ) with hf
  have hfcontOn : ContinuousOn f (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Complex.continuous_ofReal.comp_continuousOn hg
  have hfint : IntervalIntegrable f volume 0 1 := hfcontOn.intervalIntegrable
  have hfsq : IntervalIntegrable (fun x : ℝ => ‖f x‖ ^ 2) volume 0 1 :=
    ((hfcontOn.norm).pow 2).intervalIntegrable
  have hL2 : MemLp (Chemotaxis.CosineParsevalTransfer.unitIntervalEvenReflection f) 2
      (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    evenReflection_memLp_two_of_continuousOn hg
  have hsum := (unitIntervalNeumannCosineCoeff_l2_bound hfint hL2 hfsq).1
  rw [memHSigma_zero]
  -- `cosineCoeffs g k = unitIntervalNeumannCosineCoeff (↑∘g) k` definitionally.
  exact hsum.congr (fun k => by rw [cosineCoeffs])
end Chemotaxis.Paper2.ChiNegCloseBaseSeed
end
end


