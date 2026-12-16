-- Prove2me | Definitions.hex_e0.hex_12.Def_Chemotaxis_Paper3_IntervalDomainL2ProductBounds
-- name    : Chemotaxis_Paper3_IntervalDomainL2ProductBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:19.626426+00:00
-- url     : https://prove2.me/theorems/e012b57a-f193-5b65-bf3c-5fff68f2e22a
-- title:
--   Product and comparison estimates in interval $L^2$
-- statement:
--   The bundle defines the size of a real profile $f$ by
--   $$
--   \|f\|_{2,I}=\left(\int_0^1 f(x)^2\,dx\right)^{1/2}.
--   $$
--   This size equals $c$ for a constant $c\ge 0$, and the square integral is nonnegative. Unit-interval Lebesgue measure is concentrated on $(0,1)$ up to a null set. If $B\ge 0$, $f$ is almost everywhere strongly measurable, $g\in L^2(0,1)$, and $|f(x)|\le B|g(x)|$ for every $x\in(0,1)$, then $f\in L^2(0,1)$. Under the same interior domination, two $L^2$ profiles satisfy $\|f\|_{2,I}\le B\|g\|_{2,I}$. An $L^2$ profile bounded in absolute value by $B$ on $(0,1)$ has size at most $B$. For $f,g\in L^2(0,1)$, the sum has size at most $\sqrt{2}(\|f\|_{2,I}+\|g\|_{2,I})$. Almost everywhere strong measurability and the bound $|f(x)|\le B$ for all $x\in[0,1]$ also suffice for $L^2$ membership. Both an $L^2$ profile and its square are integrable over $[0,1]$. Finally, if $g'(x)=d(x)$ for every $x\in(0,1)$ and $|d(x)|\le B$ for every $x\in[0,1]$, then $d\in L^2(0,1)$.
--
--   These auxiliary estimates control products and finite sums of flux profiles in $L^2$, while allowing the pointwise domination used for the flux derivative to hold only in the interior.
-- source:
--   Chemotaxis/Paper3/IntervalDomainL2ProductBounds.lean, lines 12-206, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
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
noncomputable section
def intervalL2Size (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2)
theorem intervalL2Size_const {c : ℝ} (hc : 0 ≤ c) :
    intervalL2Size (fun _x : ℝ => c) = c := by
  unfold intervalL2Size
  have hint : (∫ _x in (0 : ℝ)..1, c ^ 2) = c ^ 2 := by
    simp
  rw [hint, Real.sqrt_sq hc]
 theorem memLp_sq_intervalIntegrable
    {f : ℝ → ℝ} (hf : MemLp f 2 (intervalMeasure 1)) :
    IntervalIntegrable (fun x => (f x) ^ 2) volume 0 1 := by
  have hsq := hf.integrable_sq
  change IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (0 : ℝ) 1) volume at hsq
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0 : ℝ) ≤ 1)]
  exact hsq.mono_set Set.Ioc_subset_Icc_self
theorem ae_intervalMeasure_one_mem_Ioo :
    ∀ᵐ x ∂ intervalMeasure 1, x ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold intervalMeasure intervalSet
  have hrestrict : volume.restrict (Set.Icc (0 : ℝ) 1) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc.symm
  rw [hrestrict]
  exact ae_restrict_mem measurableSet_Ioo
theorem intervalL2Size_sq_integral_nonneg (f : ℝ → ℝ) :
    0 ≤ ∫ x in (0 : ℝ)..1, (f x) ^ 2 :=
  intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
/-- An interior pointwise domination by an `L²` profile gives interval `L²`
membership.  Endpoints are deliberately absent: they are null for interval
Lebesgue measure and the physical route-(a) derivative identity is only an
interior identity. -/
theorem memLp_two_of_pointwise_mul_Ioo
    {f g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : AEStronglyMeasurable f (intervalMeasure 1))
    (hg : MemLp g 2 (intervalMeasure 1))
    (hfg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x| ≤ B * |g x|) :
    MemLp f 2 (intervalMeasure 1) := by
  have hdom : ∀ᵐ x ∂ intervalMeasure 1, ‖f x‖ ≤ ‖B * g x‖ := by
    filter_upwards [ae_intervalMeasure_one_mem_Ioo] with x hx
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB] using hfg x hx
  exact (hg.const_mul B).mono hf hdom
/-- Multiplication by a bounded physical factor is bounded on interval `L²`. -/
theorem intervalL2Size_le_of_pointwise_mul
    {f g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : MemLp f 2 (intervalMeasure 1))
    (hg : MemLp g 2 (intervalMeasure 1))
    (hfg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x| ≤ B * |g x|) :
    intervalL2Size f ≤ B * intervalL2Size g := by
  have hfsq := memLp_sq_intervalIntegrable hf
  have hgsq := memLp_sq_intervalIntegrable hg
  have hmajor : IntervalIntegrable
      (fun x => B ^ 2 * (g x) ^ 2) volume 0 1 :=
    hgsq.const_mul (B ^ 2)
  have hae : (fun x => (f x) ^ 2) ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      (fun x => B ^ 2 * (g x) ^ 2) := by
    have hrestrict : volume.restrict (Set.Icc (0 : ℝ) 1) =
        volume.restrict (Set.Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc.symm
    rw [hrestrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := hfg x hx
    have hsquared := mul_self_le_mul_self (abs_nonneg (f x)) h
    calc
      (f x) ^ 2 = |f x| ^ 2 := by rw [sq_abs]
      _ ≤ (B * |g x|) ^ 2 := by simpa [pow_two] using hsquared
      _ = B ^ 2 * (g x) ^ 2 := by rw [mul_pow, sq_abs]
  have hint : (∫ x in (0 : ℝ)..1, (f x) ^ 2) ≤
      B ^ 2 * (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
    calc
      _ ≤ ∫ x in (0 : ℝ)..1, B ^ 2 * (g x) ^ 2 :=
        intervalIntegral.integral_mono_ae_restrict
          (by norm_num) hfsq hmajor hae
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  unfold intervalL2Size
  calc
    Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2) ≤
        Real.sqrt (B ^ 2 * (∫ x in (0 : ℝ)..1, (g x) ^ 2)) :=
      Real.sqrt_le_sqrt hint
    _ = B * Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hB]
theorem intervalL2Size_le_of_pointwise_abs_bound
    {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : MemLp f 2 (intervalMeasure 1))
    (hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x| ≤ B) :
    intervalL2Size f ≤ B := by
  have hone : MemLp (fun _x : ℝ => (1 : ℝ)) 2 (intervalMeasure 1) :=
    memLp_const 1
  have hmul := intervalL2Size_le_of_pointwise_mul hB hf hone (by
    intro x hx
    simpa using hbound x hx)
  simpa [intervalL2Size_const (by norm_num : (0 : ℝ) ≤ 1)] using hmul
/-- Coarse Minkowski bound sufficient for the finite seven-term flux
expansion.  The harmless `sqrt 2` avoids importing a separate `Lp`-norm
identification theorem. -/
theorem intervalL2Size_add_le
    {f g : ℝ → ℝ}
    (hf : MemLp f 2 (intervalMeasure 1))
    (hg : MemLp g 2 (intervalMeasure 1)) :
    intervalL2Size (fun x => f x + g x) ≤
      Real.sqrt 2 * (intervalL2Size f + intervalL2Size g) := by
  have hsum : MemLp (fun x => f x + g x) 2 (intervalMeasure 1) := hf.add hg
  have hsumsq := memLp_sq_intervalIntegrable hsum
  have hfsq := memLp_sq_intervalIntegrable hf
  have hgsq := memLp_sq_intervalIntegrable hg
  have hmajor : IntervalIntegrable
      (fun x => 2 * (f x) ^ 2 + 2 * (g x) ^ 2) volume 0 1 :=
    (hfsq.const_mul 2).add (hgsq.const_mul 2)
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (f x + g x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (g x) ^ 2 := by
    intro x _
    nlinarith [sq_nonneg (f x - g x)]
  have hint : (∫ x in (0 : ℝ)..1, (f x + g x) ^ 2) ≤
      2 * (∫ x in (0 : ℝ)..1, (f x) ^ 2) +
        2 * (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
    calc
      _ ≤ ∫ x in (0 : ℝ)..1,
          (2 * (f x) ^ 2 + 2 * (g x) ^ 2) :=
        intervalIntegral.integral_mono_on (by norm_num) hsumsq hmajor hpoint
      _ = (∫ x in (0 : ℝ)..1, 2 * (f x) ^ 2) +
          ∫ x in (0 : ℝ)..1, 2 * (g x) ^ 2 := by
        rw [intervalIntegral.integral_add
          (hfsq.const_mul 2) (hgsq.const_mul 2)]
      _ = _ := by simp only [intervalIntegral.integral_const_mul]
  let If : ℝ := ∫ x in (0 : ℝ)..1, (f x) ^ 2
  let Ig : ℝ := ∫ x in (0 : ℝ)..1, (g x) ^ 2
  have hIf : 0 ≤ If := intervalL2Size_sq_integral_nonneg f
  have hIg : 0 ≤ Ig := intervalL2Size_sq_integral_nonneg g
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hIfRoot : Real.sqrt If ^ 2 = If := Real.sq_sqrt hIf
  have hIgRoot : Real.sqrt Ig ^ 2 = Ig := Real.sq_sqrt hIg
  have hcross : 0 ≤ Real.sqrt If * Real.sqrt Ig :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hroot : Real.sqrt (2 * If + 2 * Ig) ≤
      Real.sqrt 2 * (Real.sqrt If + Real.sqrt Ig) := by
    have hleft : 0 ≤ Real.sqrt (2 * If + 2 * Ig) := Real.sqrt_nonneg _
    have hright : 0 ≤ Real.sqrt 2 * (Real.sqrt If + Real.sqrt Ig) := by
      positivity
    apply (sq_le_sq₀ hleft hright).1
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * If + 2 * Ig)]
    nlinarith
  unfold intervalL2Size
  calc
    Real.sqrt (∫ x in (0 : ℝ)..1, (f x + g x) ^ 2) ≤
        Real.sqrt (2 * If + 2 * Ig) := by
      apply Real.sqrt_le_sqrt
      simpa [If, Ig] using hint
    _ ≤ Real.sqrt 2 * (Real.sqrt If + Real.sqrt Ig) := hroot
    _ = _ := by rfl
/-- A pointwise bounded measurable profile belongs to interval `L²`. -/
theorem memLp_two_of_pointwise_abs_bound
    {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : AEStronglyMeasurable f (intervalMeasure 1))
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B) :
    MemLp f 2 (intervalMeasure 1) := by
  have hone : MemLp (fun _x : ℝ => (1 : ℝ)) 2 (intervalMeasure 1) :=
    memLp_const 1
  have hdom : ∀ᵐ x ∂ intervalMeasure 1, ‖f x‖ ≤ ‖B * (1 : ℝ)‖ := by
    have hmem : ∀ᵐ x ∂ intervalMeasure 1, x ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hB] using hbound x hx
  exact (hone.const_mul B).mono hf hdom
theorem MemLp.intervalIntegrable_two_unit
    {f : ℝ → ℝ} (hf : MemLp f 2 (intervalMeasure 1)) :
    IntervalIntegrable f volume 0 1 := by
  have hint := hf.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  change IntegrableOn f (Set.Icc (0 : ℝ) 1) volume at hint
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0 : ℝ) ≤ 1)]
  exact hint.mono_set Set.Ioc_subset_Icc_self
/-- Interior classical differentiability supplies measurability of the named
derivative profile; a closed-interval pointwise bound then supplies `L²`. -/
theorem memLp_two_of_hasDerivAt_Ioo_and_abs_bound_Icc
    {g d : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (d x) x)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |d x| ≤ B) :
    MemLp d 2 (intervalMeasure 1) := by
  have hmeas : AEStronglyMeasurable d (intervalMeasure 1) := by
    refine (measurable_deriv g).aestronglyMeasurable.congr ?_
    filter_upwards [ae_intervalMeasure_one_mem_Ioo] with x hx
    exact (hderiv x hx).deriv
  exact memLp_two_of_pointwise_abs_bound hB hmeas hbound
end
end Chemotaxis.Paper3
end


