-- Prove2me | Definitions.hex_52.hex_a6.Def_Chemotaxis_PDE_Interval_IntervalFullKernelLeibniz
-- name    : Chemotaxis_PDE_Interval_IntervalFullKernelLeibniz
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:21:04.164305+00:00
-- url     : https://prove2.me/theorems/52a67df4-ce5f-569f-b5cd-908e612e1f36
-- title:
--   Spatial differentiation of the full Neumann Duhamel source integral
-- statement:
--   Let $G_\tau$ be the heat kernel on $\mathbb R$ for $\tau>0$. The full Neumann heat kernel on $[0,1]$ is the period-two image sum $K_\tau(x,y)=\sum_{k\in\mathbb Z}[G_\tau(x-y+2k)+G_\tau(x+y+2k)]$. The associated propagator is $(S_\tau f)(x)=\int_0^1 K_\tau(x,y)f(y)\,dy$, with homogeneous Neumann boundary conditions at $0$ and $1$ and with the observation variable $x$ allowed to range over $\mathbb R$. Spatial integrability is taken with respect to Lebesgue measure restricted to $[0,1]$.
--
--   Fix $t>0$. Let $F$ be real-valued on $\mathbb R\times\mathbb R$ and suppose that $F(s,\cdot)$ is integrable on $[0,1]$ for every $s\in\mathbb R$. Assume there is a constant $C\geq0$ such that $|F(s,y)|\leq C$ for every $s\in\mathbb R$ and every $y\in\mathbb R$. Fix $x_0\in\mathbb R$. For every $x\in\mathbb R$, assume that $s\mapsto(S_{t-s}F(s,\cdot))(x)$ is almost everywhere strongly measurable with respect to Lebesgue measure restricted to $(0,t]$. Assume the same measurability for $s\mapsto\left.\partial_x(S_{t-s}F(s,\cdot))(x)\right|_{x=x_0}$ and assume that $s\mapsto C(t-s)^{-1/2}/\sqrt{\pi}$ is interval-integrable from $0$ to $t$. The source integral is differentiable at $x_0$ and satisfies
--   $$
--   \left.\frac{d}{dx}\left(\int_0^t (S_{t-s}F(s,\cdot))(x)\,ds\right)\right|_{x=x_0}
--   =
--   \int_0^t\left.\partial_x(S_{t-s}F(s,\cdot))(x)\right|_{x=x_0}\,ds.
--   $$
--   The gradient integrand is itself interval-integrable from $0$ to $t$ under the same hypotheses except that measurability of the undifferentiated integrand is not required for this auxiliary conclusion.
--
--   For positive times the kernel is nonnegative for all real $x$ and $y$, and its $y$-slice is integrable with mass one on $[0,1]$ for every real $x$. If $M\geq0$ and $|f(y)|\leq M$ for every real $y$, then $|(S_\tau f)(x)|\leq M$ for every real $x$ and every $\tau>0$. For almost everywhere strongly measurable $f$ on $[0,1]$ with a uniform pointwise bound on $\mathbb R$, the propagator is differentiable at every real $x$, with derivative $\int_0^1\partial_x K_\tau(x,y)f(y)\,dy$. At each positive time the kernel derivative has a finite uniform bound over $|z-x|\leq1$ and $|y|\leq1$ for each fixed $x\in\mathbb R$. For $0\leq s<t$ the time-slice gradient satisfies $|\partial_x(S_{t-s}F(s,\cdot))(x)|\leq C(t-s)^{-1/2}/\sqrt{\pi}$ for every real $x$.
--
--   The identity permits the spatial derivative at $x_0$ to be taken inside the time integral in the Neumann Duhamel term. The auxiliary integrability result establishes that the resulting time integral of spatial gradients is well defined despite the singular envelope at the upper time endpoint.
-- source:
--   Chemotaxis/PDE/Interval/IntervalFullKernelLeibniz.lean, lines 29-179, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6f.hex_2d.Def_Chemotaxis_PDE_Interval_IntervalFullKernelGradEstimate
import Definitions.hex_d8.hex_be.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSupBound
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain
/-- **Full-kernel source-integral `HasDerivAt`.**  Mirror of
`intervalCoupledDuhamel_grad_integral_hasDerivAt`. -/
theorem intervalFullCoupledDuhamel_grad_integral_hasDerivAt
    {t : ℝ} (ht : 0 < t)
    {F : ℝ → ℝ → ℝ}
    (hF_int : ∀ s, MeasureTheory.Integrable (F s) (intervalMeasure 1))
    {C_source : ℝ} (hC_source_nn : 0 ≤ C_source)
    (hF_sup : ∀ s, ∀ y : ℝ, |F s y| ≤ C_source)
    (x₀ : ℝ)
    (hF_meas :
      ∀ x : ℝ,
        MeasureTheory.AEStronglyMeasurable
          (fun s : ℝ => intervalFullSemigroupOperator (t - s) (F s) x)
          (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) t)))
    (hF'_meas :
      MeasureTheory.AEStronglyMeasurable
        (fun s : ℝ =>
          deriv (fun z : ℝ =>
            intervalFullSemigroupOperator (t - s) (F s) z) x₀)
        (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) t)))
    (hDom_int :
      IntervalIntegrable
        (fun s : ℝ =>
          Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * C_source * (t - s) ^ (-(1/2 : ℝ)))
        MeasureTheory.volume (0 : ℝ) t) :
    HasDerivAt
      (fun x : ℝ =>
        ∫ s in (0 : ℝ)..t,
          intervalFullSemigroupOperator (t - s) (F s) x)
      (∫ s in (0 : ℝ)..t,
        deriv (fun z : ℝ =>
          intervalFullSemigroupOperator (t - s) (F s) z) x₀)
      x₀ := by
  set Cgrad :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant with hCgrad_def
  set F_p : ℝ → ℝ → ℝ :=
    fun x s => intervalFullSemigroupOperator (t - s) (F s) x with hF_p_def
  set F'_p : ℝ → ℝ → ℝ :=
    fun x s => deriv (fun z : ℝ =>
      intervalFullSemigroupOperator (t - s) (F s) z) x with hF'_p_def
  set bound : ℝ → ℝ :=
    fun s => Cgrad * C_source * (t - s) ^ (-(1/2 : ℝ)) with hbound_def
  have huIoc_eq : Set.uIoc (0 : ℝ) t = Set.Ioc (0 : ℝ) t := Set.uIoc_of_le ht.le
  have hae_ne_t : ∀ᵐ s ∂MeasureTheory.volume, s ≠ t := by
    have heq : {s : ℝ | ¬ s ≠ t} = {t} := by ext s; simp [eq_comm]
    rw [MeasureTheory.ae_iff, heq]; exact Real.volume_singleton
  have hDiff_pt : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) t →
      ∀ x ∈ (Set.univ : Set ℝ), HasDerivAt (fun x => F_p x s) (F'_p x s) x := by
    filter_upwards [hae_ne_t] with s hsne hs x _
    rw [huIoc_eq] at hs
    have htms_pos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hsne)
    have h := intervalFullSemigroupOperator_hasDerivAt_fst (t := t - s) htms_pos
      (f := F s) (hF_int s).aestronglyMeasurable (Cf := C_source) (hF_sup s) x
    simp only [F_p, F'_p]
    rw [h.deriv]
    exact h
  have hBound_pt : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) t →
      ∀ x ∈ (Set.univ : Set ℝ), ‖F'_p x s‖ ≤ bound s := by
    filter_upwards [hae_ne_t] with s hsne hs x _
    rw [huIoc_eq] at hs
    have h := intervalFullCoupledDuhamel_grad_integrand_pointwise_bound
      (t := t) (s := s) hs.1.le (lt_of_le_of_ne hs.2 hsne) (F := F s) (hF_int s)
      (C_source := C_source) hC_source_nn (hF_sup s) x
    simp only [F'_p, bound, Real.norm_eq_abs]
    calc |deriv (fun z : ℝ => intervalFullSemigroupOperator (t - s) (F s) z) x|
        ≤ Cgrad * (t - s) ^ (-(1/2 : ℝ)) * C_source := h
      _ = Cgrad * C_source * (t - s) ^ (-(1/2 : ℝ)) := by ring
  have hF_p_sup_ae :
      (fun s => ‖F_p x₀ s‖) ≤ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 t)]
        (fun _ => C_source) := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [hae_ne_t] with s hsne hs
    rw [huIoc_eq] at hs
    have htms_pos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hsne)
    have h := intervalFullSemigroupOperator_Linfty_bound (t := t - s) htms_pos
      (M := C_source) hC_source_nn (hF_sup s) x₀
    simpa [F_p, Real.norm_eq_abs] using h
  have hconst_int : IntervalIntegrable (fun _ : ℝ => C_source)
      MeasureTheory.volume (0 : ℝ) t := intervalIntegrable_const
  have hF_p_int : IntervalIntegrable (F_p x₀) MeasureTheory.volume (0 : ℝ) t :=
    IntervalIntegrable.mono_fun' (f := F_p x₀) (g := fun _ => C_source)
      hconst_int (hF_meas x₀) hF_p_sup_ae
  have hF_meas_evt :
      ∀ᶠ x in 𝓝 x₀,
        MeasureTheory.AEStronglyMeasurable (F_p x)
          (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) t)) :=
    Filter.Eventually.of_forall (fun x => hF_meas x)
  have hresult :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := t)
      (F := F_p) (F' := F'_p) (x₀ := x₀)
      (s := (Set.univ : Set ℝ))
      (bound := bound)
      (hs := Filter.univ_mem)
      (hF_meas := hF_meas_evt)
      (hF_int := hF_p_int)
      (hF'_meas := hF'_meas)
      (h_bound := hBound_pt)
      (bound_integrable := hDom_int)
      (h_diff := hDiff_pt)
  exact hresult.2
/-- **Full-kernel gradient integrand is interval-integrable in `s`** (the
`hGrad_int` ingredient): the deriv integrand is dominated by the envelope
`Cgrad·C·(t−s)^(−1/2)` (T2-a) and so interval-integrable. -/
theorem intervalFullCoupledDuhamel_grad_integrand_intervalIntegrable
    {t : ℝ} (ht : 0 < t)
    {F : ℝ → ℝ → ℝ}
    (hF_int : ∀ s, MeasureTheory.Integrable (F s) (intervalMeasure 1))
    {C_source : ℝ} (hC_source_nn : 0 ≤ C_source)
    (hF_sup : ∀ s, ∀ y : ℝ, |F s y| ≤ C_source)
    (x₀ : ℝ)
    (hF'_meas :
      MeasureTheory.AEStronglyMeasurable
        (fun s : ℝ =>
          deriv (fun z : ℝ =>
            intervalFullSemigroupOperator (t - s) (F s) z) x₀)
        (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) t)))
    (hDom_int :
      IntervalIntegrable
        (fun s : ℝ =>
          Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * C_source * (t - s) ^ (-(1/2 : ℝ)))
        MeasureTheory.volume (0 : ℝ) t) :
    IntervalIntegrable
      (fun s : ℝ =>
        deriv (fun z : ℝ =>
          intervalFullSemigroupOperator (t - s) (F s) z) x₀)
      MeasureTheory.volume (0 : ℝ) t := by
  have huIoc_eq : Set.uIoc (0 : ℝ) t = Set.Ioc (0 : ℝ) t := Set.uIoc_of_le ht.le
  have hae_ne_t : ∀ᵐ s ∂MeasureTheory.volume, s ≠ t := by
    have heq : {s : ℝ | ¬ s ≠ t} = {t} := by ext s; simp [eq_comm]
    rw [MeasureTheory.ae_iff, heq]; exact Real.volume_singleton
  refine IntervalIntegrable.mono_fun'
    (g := fun s : ℝ => Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
      * C_source * (t - s) ^ (-(1/2 : ℝ)))
    hDom_int hF'_meas ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hae_ne_t] with s hsne hs
  rw [huIoc_eq] at hs
  have h := intervalFullCoupledDuhamel_grad_integrand_pointwise_bound
    (t := t) (s := s) hs.1.le (lt_of_le_of_ne hs.2 hsne) (F := F s) (hF_int s)
    (C_source := C_source) hC_source_nn (hF_sup s) x₀
  rw [Real.norm_eq_abs]
  calc |deriv (fun z : ℝ => intervalFullSemigroupOperator (t - s) (F s) z) x₀|
      ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * (t - s) ^ (-(1/2 : ℝ)) * C_source := h
    _ = Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * C_source * (t - s) ^ (-(1/2 : ℝ)) := by ring
end Chemotaxis.IntervalNeumannFullKernel
end


