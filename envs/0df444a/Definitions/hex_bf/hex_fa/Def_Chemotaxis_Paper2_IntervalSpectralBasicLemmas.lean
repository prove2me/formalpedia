-- Prove2me | Definitions.hex_bf.hex_fa.Def_Chemotaxis_Paper2_IntervalSpectralBasicLemmas
-- name    : Chemotaxis_Paper2_IntervalSpectralBasicLemmas
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:49:33.982636+00:00
-- url     : https://prove2.me/theorems/bffae310-c9bf-503f-9f82-5c07c3111d38
-- title:
--   Neumann cosine coefficients and flux pairings on the unit interval
-- statement:
--   For each $L\in\mathbb R$, let $\mu_L$ be Lebesgue measure restricted to $[0,L]$. For $n\in\mathbb N$, the cosine mode on $\mathbb R$ is $x\mapsto\cos(n\pi x)$. The raw coefficient of a complex-valued function $f$ is $\int_0^1\cos(n\pi x)f(x)\,dx$. Its normalized Neumann coefficient $C_n(f)$ is the real part of the raw coefficient for $n=0$ and twice the real part for $n\geq1$. For real-valued $f$, this gives $C_n(f)=a_n\int_0^1\cos(n\pi x)f(x)\,dx$, where $a_0=1$ and $a_n=2$ for $n\geq1$. The sine pairing $S_n(g)$ of a real-valued function $g$ is zero for $n=0$ and equals $2\int_0^1\sin(n\pi x)g(x)\,dx$ for $n\geq1$. In these coefficient formulas an integral is taken to be zero if its integrand is not Lebesgue integrable.
--
--   The auxiliary facts are that $\mu_L$ is finite for every real $L$, that each cosine mode is continuous on $\mathbb R$ with derivative $-n\pi\sin(n\pi x)$ at every $x\in\mathbb R$, and that every real-valued function continuous on $[0,1]$ is almost everywhere strongly measurable with respect to $\mu_1$ and belongs to $L^2(\mu_1)$.
--
--   Let $g$ be a real-valued function on $\mathbb R$ that is continuous on $[0,1]$. Suppose $E\subseteq\mathbb R$ is countable and $g$ has derivative $g'(x)$ at every $x\in(0,1)\setminus E$, with $g'$ taken to be zero where $g$ is not differentiable. If $g'$ is Lebesgue integrable on $[0,1]$ and $g(0)=g(1)=0$, then
--   $$
--   n\pi S_n(g)=C_n(g')\qquad\text{for every }n\in\mathbb N.
--   $$
--
--   The identity expresses each normalized Neumann cosine coefficient of the flux derivative as the corresponding sine pairing of the flux multiplied by its frequency. At zero frequency it gives $C_0(g')=0$.
-- source:
--   Chemotaxis/Paper2/IntervalSpectralBasicLemmas.lean, lines 30-126, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c6.hex_df.Def_Chemotaxis_Paper2_IntervalConjugateCosineSeries
import Definitions.hex_a8.hex_9c.Def_Chemotaxis_Paper2_IntervalDuhamelIntegrability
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
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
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
open MeasureTheory Set
open scoped BigOperators Topology ENNReal
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalConjugateCosineSeries (intervalSineInner)
open Chemotaxis.CosineSpectrum (cosineMode cosineMode_hasDerivAt)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_eq_factor_mul_integral cosineCoeffs_pos_eq_integral)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem continuous_cosineMode (n : ℕ) : Continuous (cosineMode n) := by
  change Continuous fun x : ℝ ↦ Real.cos ((n : ℝ) * Real.pi * x)
  fun_prop
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A continuous function on the closed interval belongs to `L²` for the
interval measure. -/
lemma memLp_two_of_continuousOn_Icc
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    MemLp f (2 : ℝ≥0∞) (intervalMeasure 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hfm : AEStronglyMeasurable f (intervalMeasure 1) :=
    Chemotaxis.IntervalDuhamelIntegrability.continuousOn_aestronglyMeasurable_intervalMeasure
      hf
  refine MemLp.of_bound hfm C ?_
  unfold intervalMeasure Chemotaxis.IntervalDomain.intervalSet
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa [Real.norm_eq_abs] using hC x hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- For a `C¹` flux vanishing at both endpoints, the frequency-weighted
sine pairing is the Neumann cosine coefficient of its derivative. -/
theorem freq_sineInner_eq_cosineCoeffs_deriv
    {g : ℝ → ℝ} {s_g : Set ℝ} (hs_g : s_g.Countable)
    (hgc : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg : ∀ x ∈ Set.Ioo (0 : ℝ) 1 \ s_g, HasDerivAt g (deriv g x) x)
    (hg'i : IntervalIntegrable (deriv g) volume 0 1)
    (h0 : g 0 = 0) (h1 : g 1 = 0) (n : ℕ) :
    ((n : ℝ) * Real.pi) * intervalSineInner g n =
      cosineCoeffs (deriv g) n := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
    Set.uIcc_of_le (by norm_num)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hFTC : (∫ x in (0 : ℝ)..1, deriv g x) = g 1 - g 0 :=
      MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
        g (deriv g) (by norm_num : (0 : ℝ) ≤ 1) hs_g hgc hg hg'i
    have hcoeff : cosineCoeffs (deriv g) 0 =
        ∫ x in (0 : ℝ)..1, deriv g x := by
      rw [cosineCoeffs_eq_factor_mul_integral]
      simp
    rw [hcoeff, hFTC, h0, h1]
    simp [intervalSineInner]
  · have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    have hFc : ContinuousOn (fun y ↦ cosineMode n y * g y)
        (Set.Icc (0 : ℝ) 1) :=
      ((continuous_cosineMode n).continuousOn).mul hgc
    have hFd : ∀ x ∈ Set.Ioo (0 : ℝ) 1 \ s_g,
        HasDerivAt (fun y ↦ cosineMode n y * g y)
          (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x) * g x
            + cosineMode n x * deriv g x) x := by
      intro x hx
      exact (cosineMode_hasDerivAt n x).mul (hg x hx)
    have hAi : IntervalIntegrable
        (fun x ↦ -((n : ℝ) * Real.pi) *
          Real.sin ((n : ℝ) * Real.pi * x) * g x) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [huIcc]
      exact (Continuous.continuousOn (by fun_prop)).mul hgc
    have hBi : IntervalIntegrable
        (fun x ↦ cosineMode n x * deriv g x) volume 0 1 :=
      hg'i.continuousOn_mul ((continuous_cosineMode n).continuousOn)
    have hFTC :=
      MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
        (fun y ↦ cosineMode n y * g y)
        (fun x ↦ -((n : ℝ) * Real.pi) *
            Real.sin ((n : ℝ) * Real.pi * x) * g x +
          cosineMode n x * deriv g x)
        (by norm_num : (0 : ℝ) ≤ 1) hs_g hFc hFd (hAi.add hBi)
    have hbdry : cosineMode n 1 * g 1 - cosineMode n 0 * g 0 = 0 := by
      rw [h0, h1]
      ring
    rw [hbdry] at hFTC
    have hsplit :
        (∫ x in (0 : ℝ)..1,
            -((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x) * g x) +
          (∫ x in (0 : ℝ)..1, cosineMode n x * deriv g x) = 0 := by
      rw [← intervalIntegral.integral_add hAi hBi]
      exact hFTC
    have hsin_int :
        (∫ x in (0 : ℝ)..1,
            -((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x) * g x) =
          -((n : ℝ) * Real.pi) *
            ∫ x in (0 : ℝ)..1,
              Real.sin ((n : ℝ) * Real.pi * x) * g x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    rw [cosineCoeffs_pos_eq_integral hne]
    simp only [intervalSineInner, hne, if_false]
    rw [hsin_int] at hsplit
    have hpair : (∫ x in (0 : ℝ)..1, cosineMode n x * deriv g x) =
        ((n : ℝ) * Real.pi) *
          ∫ x in (0 : ℝ)..1,
            Real.sin ((n : ℝ) * Real.pi * x) * g x := by
      linarith
    rw [show (fun x ↦ Real.cos ((n : ℝ) * Real.pi * x) * deriv g x) =
        fun x ↦ cosineMode n x * deriv g x from rfl]
    rw [hpair]
    ring
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


