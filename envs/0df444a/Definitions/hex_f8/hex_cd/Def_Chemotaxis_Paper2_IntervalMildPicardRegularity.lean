-- Prove2me | Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
-- name    : Chemotaxis_Paper2_IntervalMildPicardRegularity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:25:24.981056+00:00
-- url     : https://prove2.me/theorems/f8cde534-e1cf-5b23-8100-24733383806a
-- title:
--   Logistic source regularity and differentiation of Neumann cosine coefficients
-- statement:
--   For a real profile $g$ and real parameters $a,b,\alpha$, define $F_g(x)=g(x)(a-bg(x)^\alpha)$. On $[0,1]$ this expression agrees with the spatially lifted logistic source when $g$ is the lifted profile. A continuous function positive on a compact set is positive on an open neighborhood of that set. If $g$ is globally $C^2$ and positive on an open set, then $g^\alpha$ and $F_g$ are $C^2$ on that set. In particular, positivity on $[0,1]$ gives $C^2$ regularity of the source there. Under these global $C^2$ and interval positivity assumptions, $g'(0)=0$ gives $F_g'(0)=0$ and $F_g'(x)\to0$ as $x\downarrow0$. Likewise, $g'(1)=0$ gives $F_g'(1)=0$ and $F_g'(x)\to0$ as $x\uparrow1$. With both endpoint conditions, the source on $(0,1)$ has square-integrable weak derivatives through order two and homogeneous Neumann derivative traces. If $B\ge0$, $\alpha>0$, $a,b\ge0$, and $0<g(x)$ and $|g(x)|\le B$ throughout $[0,1]$, then $|F_g(x)|\le B(a+bB^\alpha)$ throughout that interval.
--
--   For every real-valued $f$ and every $n\in\mathbb N$, the auxiliary coefficient formula is
--   $$
--   c_n(f)=\kappa_n\int_0^1\cos(n\pi x)f(x)\,dx,\qquad \kappa_0=1,\quad \kappa_n=2\quad(n\ge1).
--   $$
--   In particular, $|c_0(f)|\le\int_0^1|f(x)|\,dx$. If $f$ is continuous on $[0,1]$ and $|f(x)|\le B$ there with $B\ge0$, then $|c_0(f)|\le B$ and $|c_n(f)|\le2B$ for every $n$. For a time-dependent profile with interval-integrable slices near $\tau$, suppose that at every $x\in(0,1)$ the time derivative is $h(s,x)$ for every $|s-\tau|<\delta$, and that $h$ is jointly continuous on $[\tau-\delta,\tau+\delta]\times[0,1]$, where $\delta>0$. The derivative of $s\mapsto c_n(f(s,\cdot))$ at $\tau$ is then $c_n(h(\tau,\cdot))$. For $\alpha>0$, if a scalar function $v$ is differentiable at $\sigma$ with $v(\sigma)>0$, the derivative of its logistic source there is $v'(\sigma)(a-b(1+\alpha)v(\sigma)^\alpha)$.
--
--   The regularity and trace results identify when the source belongs to the weak Neumann $H^2$ class. The coefficient identities, bounds, and time differentiation rule describe the source in the Neumann cosine expansion.
-- source:
--   Chemotaxis/Paper2/IntervalMildPicardRegularity.lean, lines 73-642, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ab.hex_49.Def_Chemotaxis_PDE_Interval_IntervalWeakNeumannSourceDecay
import Definitions.hex_63.hex_d3.Def_Chemotaxis_Paper2_IntervalGradientDuhamelMap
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
open Chemotaxis.Paper2
open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity (intervalDomainInteriorMeasure)
noncomputable section
namespace Chemotaxis.IntervalMildPicardRegularity
/-- The logistic source function: `F(x) = g(x) · (a − b · g(x)^α)`. -/
def logisticSourceFun (a b α : ℝ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => g x * (a - b * g x ^ α)
/-- A globally `C²` function positive on a compact set is positive on an
open neighborhood of that set. -/
theorem exists_pos_neighborhood_of_compact_positive
    {g : ℝ → ℝ} (hg : Continuous g) {K : Set ℝ} (_hK : IsCompact K)
    (hpos : ∀ x ∈ K, 0 < g x) :
    ∃ U : Set ℝ, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, 0 < g x := by
  refine ⟨g ⁻¹' Set.Ioi 0, hg.isOpen_preimage _ isOpen_Ioi,
    fun x hx => ?_, fun x hx => hx⟩
  exact hpos x hx
/-- `ContDiffOn ℝ 2 (g ^ α)` on an open set where `g > 0`, from `g` globally C². -/
theorem contDiffOn_rpow_of_contDiff_pos
    {g : ℝ → ℝ} {α : ℝ} {U : Set ℝ}
    (hg : ContDiff ℝ 2 g) (_hU : IsOpen U)
    (hpos : ∀ x ∈ U, 0 < g x) :
    ContDiffOn ℝ 2 (fun x => g x ^ α) U :=
  hg.contDiffOn.rpow_const_of_ne (fun x hx => ne_of_gt (hpos x hx))
/-- `ContDiffOn ℝ 2` for the logistic source on an open set where `g > 0`. -/
theorem logisticSourceFun_contDiffOn_of_contDiff_pos
    {a b α : ℝ} {g : ℝ → ℝ} {U : Set ℝ}
    (hg : ContDiff ℝ 2 g) (hU : IsOpen U)
    (hpos : ∀ x ∈ U, 0 < g x) :
    ContDiffOn ℝ 2 (logisticSourceFun a b α g) U := by
  unfold logisticSourceFun
  apply ContDiffOn.mul hg.contDiffOn
  apply ContDiffOn.sub contDiffOn_const
  exact (contDiffOn_rpow_of_contDiff_pos hg hU hpos).const_smul b
/-- `ContDiffOn ℝ 2` for the logistic source on `[0,1]` from globally C² + positive. -/
theorem logisticSourceFun_contDiffOn_Icc
    {a b α : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < g x) :
    ContDiffOn ℝ 2 (logisticSourceFun a b α g) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨U, hUopen, hKU, hUpos⟩ :=
    exists_pos_neighborhood_of_compact_positive hg.continuous isCompact_Icc hpos
  exact (logisticSourceFun_contDiffOn_of_contDiff_pos hg hUopen hUpos).mono hKU
/-- Neumann BC at `x = 0` for the logistic source. -/
theorem logisticSourceFun_deriv_zero_at_zero
    {a b α : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < g x)
    (hdg0 : deriv g 0 = 0) :
    deriv (logisticSourceFun a b α g) 0 = 0 := by
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hg0_pos : 0 < g 0 := hpos 0 h0mem
  have hg0_ne : g 0 ≠ 0 := ne_of_gt hg0_pos
  -- g is differentiable everywhere
  have hg_diff : DifferentiableAt ℝ g 0 := hg.differentiable (by norm_num) 0
  -- g^α is differentiable at 0 (since g(0) > 0)
  have hgα_diff : DifferentiableAt ℝ (fun x => g x ^ α) 0 :=
    hg_diff.hasDerivAt.rpow_const (Or.inl hg0_ne) |>.differentiableAt
  -- F = g * (a - b * g^α), deriv F = deriv g * (a - b * g^α) + g * deriv(a - b * g^α)
  set h : ℝ → ℝ := fun x => a - b * g x ^ α with hh_def
  have hh_diff : DifferentiableAt ℝ h 0 :=
    (differentiableAt_const a).sub (hgα_diff.const_mul b)
  -- F = g * h where h = a - b * g^α
  -- deriv F 0 = deriv g 0 * h 0 + g 0 * deriv h 0
  have hF_deriv : HasDerivAt (logisticSourceFun a b α g)
      (deriv g 0 * h 0 + g 0 * deriv h 0) 0 := by
    have : logisticSourceFun a b α g = fun x => g x * h x := by
      ext x; simp [logisticSourceFun, hh_def]
    rw [this]
    exact hg_diff.hasDerivAt.mul hh_diff.hasDerivAt
  rw [hF_deriv.deriv, hdg0, zero_mul, zero_add]
  -- deriv(g^α)(0) = deriv g 0 * α * g(0)^(α-1) = 0
  have hdgα : HasDerivAt (fun x => g x ^ α)
      (deriv g 0 * α * g 0 ^ (α - 1)) 0 :=
    hg_diff.hasDerivAt.rpow_const (Or.inl hg0_ne)
  have hdgα_val : deriv (fun x => g x ^ α) 0 = 0 := by
    rw [hdgα.deriv, hdg0, zero_mul, zero_mul]
  -- deriv h 0 = 0 - b * deriv(g^α) 0 = -b * 0 = 0
  have hdh_hasDerivAt : HasDerivAt h
      (0 - b * (deriv g 0 * α * g 0 ^ (α - 1))) 0 := by
    exact (hasDerivAt_const 0 a).sub (hdgα.const_mul b)
  have hdh_val : deriv h 0 = 0 := by
    rw [hdh_hasDerivAt.deriv, hdg0, zero_mul, zero_mul, mul_zero,
        sub_zero]
  rw [hdh_val, mul_zero]
/-- Neumann BC at `x = 1` for the logistic source. -/
theorem logisticSourceFun_deriv_zero_at_one
    {a b α : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < g x)
    (hdg1 : deriv g 1 = 0) :
    deriv (logisticSourceFun a b α g) 1 = 0 := by
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hg1_pos : 0 < g 1 := hpos 1 h1mem
  have hg1_ne : g 1 ≠ 0 := ne_of_gt hg1_pos
  have hg_diff : DifferentiableAt ℝ g 1 := hg.differentiable (by norm_num) 1
  have hgα_diff : DifferentiableAt ℝ (fun x => g x ^ α) 1 :=
    hg_diff.hasDerivAt.rpow_const (Or.inl hg1_ne) |>.differentiableAt
  set h : ℝ → ℝ := fun x => a - b * g x ^ α with hh_def
  have hh_diff : DifferentiableAt ℝ h 1 :=
    (differentiableAt_const a).sub (hgα_diff.const_mul b)
  -- F = g * h where h = a - b * g^α
  -- deriv F 1 = deriv g 1 * h 1 + g 1 * deriv h 1 = 0 * h 1 + g 1 * deriv h 1
  have hF_deriv : HasDerivAt (logisticSourceFun a b α g)
      (deriv g 1 * h 1 + g 1 * deriv h 1) 1 := by
    have : logisticSourceFun a b α g = fun x => g x * h x := by
      ext x; simp [logisticSourceFun, hh_def]
    rw [this]
    exact hg_diff.hasDerivAt.mul hh_diff.hasDerivAt
  rw [hF_deriv.deriv, hdg1, zero_mul, zero_add]
  have hdgα : HasDerivAt (fun x => g x ^ α)
      (deriv g 1 * α * g 1 ^ (α - 1)) 1 :=
    hg_diff.hasDerivAt.rpow_const (Or.inl hg1_ne)
  have hdgα_val : deriv (fun x => g x ^ α) 1 = 0 := by
    rw [hdgα.deriv, hdg1, zero_mul, zero_mul]
  have hdh_hasDerivAt : HasDerivAt h
      (0 - b * (deriv g 1 * α * g 1 ^ (α - 1))) 1 := by
    exact (hasDerivAt_const 1 a).sub (hdgα.const_mul b)
  have hdh_val : deriv h 1 = 0 := by
    rw [hdh_hasDerivAt.deriv, hdg1, zero_mul, zero_mul, mul_zero,
        sub_zero]
  rw [hdh_val, mul_zero]
/-- One-sided Neumann limit at `x = 0` for the logistic source.

Since `g` is globally C² and positive on `[0,1]`, by continuity `g > 0` on
an open neighborhood of `[0,1]`.  On this neighborhood the logistic source
is C², hence C¹, hence its derivative is continuous.  Combined with
`deriv F 0 = 0`, the limit follows. -/
theorem logisticSourceFun_tendsto_deriv_left
    {a b α : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < g x)
    (hdg0 : deriv g 0 = 0) :
    Filter.Tendsto (deriv (logisticSourceFun a b α g))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨U, hUopen, hKU, hUpos⟩ :=
    exists_pos_neighborhood_of_compact_positive hg.continuous
      isCompact_Icc hpos
  have hF_C2 : ContDiffOn ℝ 2 (logisticSourceFun a b α g) U :=
    logisticSourceFun_contDiffOn_of_contDiff_pos
      (a := a) (b := b) (α := α) hg hUopen hUpos
  have hF_C1 : ContDiffOn ℝ 1 (logisticSourceFun a b α g) U :=
    hF_C2.of_le (by norm_num)
  have hd_cont :
      ContinuousOn (deriv (logisticSourceFun a b α g)) U :=
    hF_C1.continuousOn_deriv_of_isOpen hUopen (by norm_num)
  have h0mem : (0 : ℝ) ∈ U := hKU (by constructor <;> norm_num)
  have hd0 : deriv (logisticSourceFun a b α g) 0 = 0 :=
    logisticSourceFun_deriv_zero_at_zero hg hpos hdg0
  have hca : ContinuousAt (deriv (logisticSourceFun a b α g)) 0 :=
    hd_cont.continuousAt (hUopen.mem_nhds h0mem)
  -- ContinuousAt = Tendsto _ (nhds 0) (nhds (f 0)) = Tendsto _ (nhds 0) (nhds 0)
  rw [ContinuousAt, hd0] at hca
  exact hca.mono_left nhdsWithin_le_nhds
/-- One-sided Neumann limit at `x = 1` for the logistic source. -/
theorem logisticSourceFun_tendsto_deriv_right
    {a b α : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < g x)
    (hdg1 : deriv g 1 = 0) :
    Filter.Tendsto (deriv (logisticSourceFun a b α g))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  obtain ⟨U, hUopen, hKU, hUpos⟩ :=
    exists_pos_neighborhood_of_compact_positive hg.continuous
      isCompact_Icc hpos
  have hF_C2 : ContDiffOn ℝ 2 (logisticSourceFun a b α g) U :=
    logisticSourceFun_contDiffOn_of_contDiff_pos
      (a := a) (b := b) (α := α) hg hUopen hUpos
  have hF_C1 : ContDiffOn ℝ 1 (logisticSourceFun a b α g) U :=
    hF_C2.of_le (by norm_num)
  have hd_cont :
      ContinuousOn (deriv (logisticSourceFun a b α g)) U :=
    hF_C1.continuousOn_deriv_of_isOpen hUopen (by norm_num)
  have h1mem : (1 : ℝ) ∈ U := hKU (by constructor <;> norm_num)
  have hd1 : deriv (logisticSourceFun a b α g) 1 = 0 :=
    logisticSourceFun_deriv_zero_at_one hg hpos hdg1
  have hca : ContinuousAt (deriv (logisticSourceFun a b α g)) 1 :=
    hd_cont.continuousAt (hUopen.mem_nhds h1mem)
  rw [ContinuousAt, hd1] at hca
  exact hca.mono_left nhdsWithin_le_nhds
/-- Full package: `IntervalWeakH2Neumann` for the logistic source from
globally C², positive on [0,1], with Neumann BC. -/
noncomputable def logisticSourceFun_intervalWeakH2Neumann
    {a b α : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < g x)
    (hdg0 : deriv g 0 = 0) (hdg1 : deriv g 1 = 0) :
    IntervalWeakH2Neumann (logisticSourceFun a b α g) :=
  intervalWeakH2Neumann_of_contDiffOn
    (logisticSourceFun_contDiffOn_Icc hg hpos)
    (logisticSourceFun_tendsto_deriv_left hg hpos hdg0)
    (logisticSourceFun_tendsto_deriv_right hg hpos hdg1)
    (logisticSourceFun_deriv_zero_at_zero hg hpos hdg0)
    (logisticSourceFun_deriv_zero_at_one hg hpos hdg1)
/-- The zeroth cosine coefficient equals `∫₀¹ f(x) dx` (no factor of 2). -/
theorem cosineCoeffs_zero_eq_integral (f : ℝ → ℝ) :
    cosineCoeffs f 0 =
      (∫ x in (0 : ℝ)..1, f x) := by
  simp only [cosineCoeffs,
    Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff,
    Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
  -- Goal is: `if True then (...).re else 2 * (...).re = ∫₀¹ f x`
  simp only [if_true]
  -- The integrand is `(↑(1:ℝ) : ℂ) * ↑(f x)`, simplify to `↑(f x)`
  have : (fun x : ℝ => ((1 : ℝ) : ℂ) * ((f x : ℝ) : ℂ)) =
      (fun x : ℝ => ((f x : ℝ) : ℂ)) := by
    funext x; rw [Complex.ofReal_one, one_mul]
  rw [this, intervalIntegral.integral_ofReal, Complex.ofReal_re]
/-- `|cosineCoeffs f 0| ≤ ∫₀¹ |f(x)| dx`. -/
theorem cosineCoeffs_zero_abs_le_integral_abs
    (f : ℝ → ℝ) :
    |cosineCoeffs f 0| ≤ ∫ x in (0 : ℝ)..1, |f x| := by
  rw [cosineCoeffs_zero_eq_integral]
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have := intervalIntegral.norm_integral_le_integral_norm h01 (f := f) (μ := volume)
  simp only [Real.norm_eq_abs] at this
  exact this
/-- `|cosineCoeffs f 0| ≤ B` when `f` is continuous on `[0,1]` and `|f(x)| ≤ B`
everywhere on `[0,1]`. -/
theorem cosineCoeffs_zero_abs_le_of_bound
    {f : ℝ → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B) :
    |cosineCoeffs f 0| ≤ B := by
  have hf_int : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hcont.integrableOn_compact isCompact_Icc
  calc |cosineCoeffs f 0|
      ≤ ∫ x in (0 : ℝ)..1, |f x| :=
        cosineCoeffs_zero_abs_le_integral_abs f
    _ ≤ ∫ _ in (0 : ℝ)..1, B := by
        apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
          (hf_int.norm) (intervalIntegrable_const)
        intro x hx
        exact hbd x (Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ hx)
    _ = B := by simp
/-- The logistic source is bounded on `[0,1]` when the profile is bounded. -/
theorem logisticSourceFun_abs_le_of_bound
    {a b α : ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ B)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < g x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |logisticSourceFun a b α g x| ≤ B * (a + b * B ^ α) := by
  intro x hx
  simp only [logisticSourceFun]
  have hgx_pos : 0 < g x := hpos x hx
  have hgx_le : g x ≤ B := by
    have := hbd x hx
    rw [abs_of_pos hgx_pos] at this
    exact this
  have hgx_nn : 0 ≤ g x := hgx_pos.le
  -- |g(x) * (a - b * g(x)^α)|
  rw [abs_mul]
  -- |g(x)| = g(x) since g(x) > 0
  rw [abs_of_pos hgx_pos]
  -- |a - b * g(x)^α| ≤ a + b * g(x)^α ≤ a + b * B^α
  have hgα_nn : 0 ≤ g x ^ α := Real.rpow_nonneg hgx_nn α
  have hgα_le : g x ^ α ≤ B ^ α :=
    Real.rpow_le_rpow hgx_nn hgx_le hα.le
  have hbgα_nn : 0 ≤ b * g x ^ α := mul_nonneg hb hgα_nn
  have hbBα_nn : 0 ≤ b * B ^ α := mul_nonneg hb (Real.rpow_nonneg hB α)
  have hab_sum_nn : 0 ≤ a + b * g x ^ α := by linarith
  have haBα_nn : 0 ≤ a + b * B ^ α := by linarith
  have hbgα_le_bBα : b * g x ^ α ≤ b * B ^ α :=
    mul_le_mul_of_nonneg_left hgα_le hb
  have habs_le : |a - b * g x ^ α| ≤ a + b * g x ^ α := by
    rw [abs_le]
    constructor <;> linarith
  calc g x * |a - b * g x ^ α|
      ≤ g x * (a + b * g x ^ α) :=
        mul_le_mul_of_nonneg_left habs_le hgx_nn
    _ ≤ B * (a + b * B ^ α) :=
        mul_le_mul hgx_le (by linarith) hab_sum_nn hB
/-- For a real-valued `f`, the positive-mode cosine coefficient equals
`2 * ∫₀¹ cos(nπx) * f(x) dx`. -/
theorem cosineCoeffs_pos_eq_integral {f : ℝ → ℝ} {n : ℕ} (hn : n ≠ 0) :
    cosineCoeffs f n =
      2 * ∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * f x := by
  simp only [cosineCoeffs,
    Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff,
    if_neg hn,
    Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff]
  congr 1
  rw [show (fun x : ℝ =>
        (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * ((f x : ℝ) : ℂ)) =
      fun x : ℝ => ((Real.cos ((n : ℝ) * Real.pi * x) * f x : ℝ) : ℂ) from by
    funext x; push_cast; ring]
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
/-- Uniform formula: `cosineCoeffs f n = c(n) * ∫₀¹ cos(nπx) * f(x) dx`
where `c(0) = 1` and `c(n) = 2` for `n ≥ 1`. -/
theorem cosineCoeffs_eq_factor_mul_integral (f : ℝ → ℝ) (n : ℕ) :
    cosineCoeffs f n =
      (if n = 0 then 1 else 2) *
        ∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * f x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cosineCoeffs_zero_eq_integral]
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hn)]
    exact cosineCoeffs_pos_eq_integral (Nat.pos_iff_ne_zero.mp hn)
/-- **Time-Leibniz for cosine coefficients.**

If `f : ℝ → ℝ → ℝ` satisfies:
1. `f(s,·)` is interval-integrable on `[0,1]` for `s` near `τ`,
2. Each spatial point `x ∈ (0,1)` has `HasDerivAt (fun s => f s x) (f' s x) s`
   for all `s ∈ Metric.ball τ δ`,
3. `f'` is jointly continuous on `[τ-δ, τ+δ] × [0,1]`,

then `HasDerivAt (fun s => cosineCoeffs (f s) n) (cosineCoeffs (f' τ) n) τ`. -/
theorem cosineCoeffs_hasDerivAt_of_smooth_param
    {f f' : ℝ → ℝ → ℝ} {τ δ : ℝ} {n : ℕ} (hδ : 0 < δ)
    (hf_int : ∀ᶠ s in 𝓝 τ, IntervalIntegrable (f s) volume (0 : ℝ) 1)
    (h_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∀ s ∈ Metric.ball τ δ,
        HasDerivAt (fun r => f r x) (f' s x) s)
    (h_cont_deriv : ContinuousOn (Function.uncurry f')
      (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0 : ℝ) 1)) :
    HasDerivAt (fun s => cosineCoeffs (f s) n)
      (cosineCoeffs (f' τ) n) τ := by
  -- Express cosineCoeffs via the real integral formula
  have hfactor : ∀ s, cosineCoeffs (f s) n =
      (if n = 0 then 1 else 2) *
        ∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * f s x :=
    fun s => cosineCoeffs_eq_factor_mul_integral (f s) n
  -- Set up weighted integrand and its time derivative
  set g : ℝ → ℝ → ℝ := fun s x =>
    Real.cos ((n : ℝ) * Real.pi * x) * f s x
  set g' : ℝ → ℝ → ℝ := fun s x =>
    Real.cos ((n : ℝ) * Real.pi * x) * f' s x
  -- Abbreviation for the cosine weight
  have hcos_cont : Continuous (fun x : ℝ => Real.cos ((n : ℝ) * Real.pi * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id')
  -- Joint continuity of g' on the slab
  have hg'_cont_slab : ContinuousOn (Function.uncurry g')
      (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn
      (fun p : ℝ × ℝ => Real.cos ((n : ℝ) * Real.pi * p.2) * f' p.1 p.2) _
    exact ContinuousOn.mul
      (hcos_cont.comp continuous_snd).continuousOn
      h_cont_deriv
  -- Get the dominated bound from slab continuity
  obtain ⟨bound, hbound_int, hbound⟩ :=
    Chemotaxis.IntervalUnderIntegralLeibniz.exists_bound_of_continuousOn_slab hδ hg'_cont_slab
  -- Apply the real Leibniz integral rule
  have hraw : HasDerivAt
      (fun s => ∫ x in (0 : ℝ)..1, g s x)
      (∫ x in (0 : ℝ)..1, g' τ x) τ := by
    apply Chemotaxis.IntervalUnderIntegralLeibniz.intervalIntegral_hasDerivAt_time_of_local hδ
    · -- (hF_meas) AEStronglyMeasurable for g s
      filter_upwards [hf_int] with s hs
      -- cos(nπ·) is continuous, so cos·f is IntervalIntegrable when f is.
      have hgs_int : IntervalIntegrable (g s) volume 0 1 :=
        hs.continuousOn_mul hcos_cont.continuousOn
      -- IntervalIntegrable → AEStronglyMeasurable on Ioc ⊇ Ioo.
      exact hgs_int.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)
    · -- (hF_int) IntervalIntegrable for g τ at the base point
      have hτ_int := hf_int.self_of_nhds
      exact hτ_int.continuousOn_mul hcos_cont.continuousOn
    · -- (hF'_meas) AEStronglyMeasurable for g' τ
      have hf'τ_cont : ContinuousOn (f' τ) (Set.Icc (0 : ℝ) 1) := by
        -- f'(τ, ·) = (uncurry f') ∘ (Prod.mk τ), which is continuous on Icc 0 1
        -- since uncurry f' is continuous on the slab containing {τ} × Icc 0 1.
        have hτ_mem : τ ∈ Set.Icc (τ - δ) (τ + δ) := ⟨by linarith, by linarith⟩
        exact h_cont_deriv.comp
          (continuousOn_const.prodMk continuousOn_id)
          (fun x hx => Set.mk_mem_prod hτ_mem hx)
      have : ContinuousOn (g' τ) (Set.Ioo (0 : ℝ) 1) :=
        ContinuousOn.mul hcos_cont.continuousOn
          (hf'τ_cont.mono Set.Ioo_subset_Icc_self)
      exact this.aestronglyMeasurable measurableSet_Ioo
    · -- (h_bound) dominated bound
      exact hbound
    · -- (hbound_int) integrability of bound
      exact hbound_int
    · -- (h_diff) pointwise HasDerivAt on the ball
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 ?_
      refine Filter.Eventually.of_forall (fun x hx s hs => ?_)
      change HasDerivAt (fun r => Real.cos ((n : ℝ) * Real.pi * x) * f r x)
        (Real.cos ((n : ℝ) * Real.pi * x) * f' s x) s
      have hconst : HasDerivAt (fun _ : ℝ => Real.cos ((n : ℝ) * Real.pi * x)) 0 s :=
        hasDerivAt_const s _
      have hf_deriv : HasDerivAt (fun r => f r x) (f' s x) s :=
        h_diff x hx s hs
      convert hconst.mul hf_deriv using 1 <;> (try rfl)
      ring
  -- Combine: cosineCoeffs(f s)(n) = factor * ∫ g, HasDerivAt lifts through const mul
  have hgoal : HasDerivAt
      (fun s => (if n = 0 then (1 : ℝ) else 2) *
        ∫ x in (0 : ℝ)..1, g s x)
      ((if n = 0 then (1 : ℝ) else 2) *
        ∫ x in (0 : ℝ)..1, g' τ x) τ :=
    hraw.const_mul _
  have hrw_src : (fun s => cosineCoeffs (f s) n) =
      (fun s => (if n = 0 then (1 : ℝ) else 2) *
        ∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * f s x) := by
    funext s; exact hfactor s
  have hrw_tgt : cosineCoeffs (f' τ) n =
      (if n = 0 then (1 : ℝ) else 2) *
        ∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * f' τ x :=
    cosineCoeffs_eq_factor_mul_integral (f' τ) n
  rw [hrw_src, hrw_tgt]
  exact hgoal
/-- Pointwise `HasDerivAt` for the logistic source in the time parameter.

If `f : ℝ → ℝ` is a time-parameterized value with `f σ > 0` and
`HasDerivAt f f' σ`, then:
  `d/dσ [f(r)·(a − b·f(r)^α)] = f'·(a − b·(1+α)·f(σ)^α)`. -/
theorem logisticSourceFun_hasDerivAt_time
    {a b α : ℝ} (_hα : 0 < α)
    {f : ℝ → ℝ} {f' σ : ℝ}
    (hf_pos : 0 < f σ)
    (hf_deriv : HasDerivAt f f' σ) :
    HasDerivAt (fun r => f r * (a - b * (f r) ^ α))
      (f' * (a - b * (1 + α) * (f σ) ^ α)) σ := by
  have hf_ne : f σ ≠ 0 := ne_of_gt hf_pos
  have hpow : HasDerivAt (fun r => (f r) ^ α)
      (f' * α * (f σ) ^ (α - 1)) σ :=
    hf_deriv.rpow_const (Or.inl hf_ne)
  have hh_deriv : HasDerivAt (fun r => a - b * (f r) ^ α)
      (0 - b * (f' * α * (f σ) ^ (α - 1))) σ :=
    (hasDerivAt_const σ a).sub (hpow.const_mul b)
  have hprod := hf_deriv.mul hh_deriv
  suffices heq : f' * (a - b * (f σ) ^ α) +
      f σ * (0 - b * (f' * α * (f σ) ^ (α - 1))) =
      f' * (a - b * (1 + α) * (f σ) ^ α) by
    rwa [heq] at hprod
  have hrpow : f σ * (f σ) ^ (α - 1) = (f σ) ^ α := by
    rw [mul_comm, ← Real.rpow_add_one hf_ne]
    congr 1; ring
  linear_combination f' * (-b * α) * hrpow
/-- On `[0,1]`, the domain-lifted logistic source is the scalar logistic
source applied to the lifted profile. -/
theorem logisticLifted_eq_logisticSourceFun_on_Icc
    (p : CM2Params) (w : intervalDomainPoint → ℝ) :
    Set.EqOn (logisticLifted p w)
      (logisticSourceFun p.a p.b p.α (intervalDomainLift w))
      (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  simp [logisticLifted, Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
    logisticSourceFun, intervalDomainLift, hx]
/-- Cosine coefficients of a bounded continuous function on `[0,1]` are uniformly bounded. -/
theorem cosineCoeffs_abs_le_of_continuous_bounded
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {B : ℝ} (hB : 0 ≤ B)
    (hfb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B) :
    ∀ n, |cosineCoeffs f n| ≤ 2 * B := by
  have _ := hB
  intro n
  have hfC : ContinuousOn (fun x : ℝ => (f x : ℂ)) (Set.Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hf
  have hint : IntervalIntegrable (fun x : ℝ => (f x : ℂ))
      volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcoeff :=
    Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff_abs_le_two_integral_norm
      hint n
  have hnorm_le : ∫ x in (0 : ℝ)..1, ‖(f x : ℂ)‖ ≤ B := by
    have hmono : ∫ x in (0 : ℝ)..1, ‖(f x : ℂ)‖ ≤
        ∫ x in (0 : ℝ)..1, B := by
      apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hint.norm) (intervalIntegrable_const)
      intro x hx
      have : ‖(f x : ℂ)‖ = |f x| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [this]
      exact hfb x hx
    calc
      ∫ x in (0 : ℝ)..1, ‖(f x : ℂ)‖ ≤ ∫ x in (0 : ℝ)..1, B := hmono
      _ = B := by simp
  calc |cosineCoeffs f n|
      ≤ 2 * ∫ x in (0 : ℝ)..1, ‖(f x : ℂ)‖ := hcoeff
    _ ≤ 2 * B := by nlinarith
end Chemotaxis.IntervalMildPicardRegularity
end
end


