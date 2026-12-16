-- Prove2me | Definitions.hex_fd.hex_21.Def_Chemotaxis_Paper2_IntervalBankChemSliceFix
-- name    : Chemotaxis_Paper2_IntervalBankChemSliceFix
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:49.037576+00:00
-- url     : https://prove2.me/theorems/fd21efd0-4c4b-5bd3-9662-9fd2beb05192
-- title:
--   Interior congruence of Neumann cosine coefficients
-- statement:
--   If two real-valued functions $f$ and $g$ agree at every $x\in(0,1)$, then their Neumann cosine coefficients on $[0,1]$ agree at every index. Writing $a_n$ for the coefficient of index $n$, the conclusion is
--   $$
--   a_n(f)=a_n(g)\qquad\text{for every }n\ge0.
--   $$
--
--   This auxiliary fact permits endpoint values to be changed without altering the cosine coefficients.
-- source:
--   Chemotaxis/Paper2/IntervalBankChemSliceFix.lean, lines 101-120, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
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
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.BankChemSliceFix
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalDomainChemotaxisDiv)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_eq_factor_mul_integral)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalCosineInversion (intervalCosine_hasSum_pointwise reflCircle)
/-- **Endpoint-insensitive cosine-coefficient congruence.**  If two functions agree
on the OPEN interior `Ioo 0 1`, their Neumann cosine coefficients agree: the
defining interval integral over `(0,1)` ignores the null endpoint set `{1}`.
(Local copy of the EWA `cosineCoeffs_congr_on_Ioo`, proved here from the
factored-integral form to avoid pulling the Wiener/EWA import.) -/
theorem cosineCoeffs_congr_on_Ioo {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = g x) (k : ℕ) :
    cosineCoeffs f k = cosineCoeffs g k := by
  rw [cosineCoeffs_eq_factor_mul_integral, cosineCoeffs_eq_factor_mul_integral]
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [MeasureTheory.ae_iff]
  apply MeasureTheory.measure_mono_null (t := ({(1 : ℝ)} : Set ℝ)) _ (by simp)
  intro x hx
  simp only [Set.mem_ofPred_eq, not_forall] at hx
  obtain ⟨hmem, hfail⟩ := hx
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Ioc] at hmem
  simp only [Set.mem_singleton_iff]
  by_contra hx1
  exact hfail (by rw [hfg x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩])
end Chemotaxis.Paper2.BankChemSliceFix
end
end


