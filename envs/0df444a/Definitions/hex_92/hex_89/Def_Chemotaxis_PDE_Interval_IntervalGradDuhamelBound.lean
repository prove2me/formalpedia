-- Prove2me | Definitions.hex_92.hex_89.Def_Chemotaxis_PDE_Interval_IntervalGradDuhamelBound
-- name    : Chemotaxis_PDE_Interval_IntervalGradDuhamelBound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:20:53.198322+00:00
-- url     : https://prove2.me/theorems/9289bc7e-28e7-5053-aaec-27b1ea158302
-- title:
--   Supremum estimates for gradient and value Duhamel terms
-- statement:
--   The time weight $s\mapsto(t-s)^{-1/2}$ is integrable on the oriented interval from $0$ to $t$ for every real $t$. For $t\ge0$ its integral is
--   $$
--   \int_0^t(t-s)^{-1/2}\,ds=2\sqrt t.
--   $$
--   Let $0\le t\le T$ and let the source paths satisfy the uniform bounds $|q(s,y)|\le C_q$ and $|r(s,y)|\le C_r$. With the respective time integrability hypotheses and a positive-lag gradient estimate with constant $C_{\mathrm{grad}}$ and time factor $(t-s)^{-1/2}$, the pointwise bounds are
--   $$
--   \left|\int_0^t\partial_x[S(t-s)q(s,\cdot)](x)\,ds\right|\le 2C_{\mathrm{grad}}\sqrt T\,C_q,\qquad
--   \left|\int_0^t[S(t-s)r(s,\cdot)](x)\,ds\right|\le TC_r.
--   $$
--   The spatial derivative in the first term acts on each propagated source before time integration. An auxiliary subtraction identity holds for real $\tau,x$ whenever both $K(\tau,x,\cdot)f$ and $K(\tau,x,\cdot)g$ are integrable over $[0,1]$.
--   $$
--   [S(\tau)(f-g)](x)=[S(\tau)f](x)-[S(\tau)g](x).
--   $$
--
--   These estimates control divergence and value source terms by factors of $\sqrt T$ and $T$, respectively. The subtraction identity allows comparison of propagated sources under the stated integrability conditions.
-- source:
--   Chemotaxis/PDE/Interval/IntervalGradDuhamelBound.lean, lines 38-176, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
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
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
noncomputable section
namespace Chemotaxis.IntervalGradDuhamelBound
/-- **The parabolic √-integral.**  `∫₀ᵗ (t−s)^{−1/2} ds = 2√t` (`t ≥ 0`):
substitute `u = t − s` then `integral_rpow` with `r = −1/2 > −1`.  This is the
finite value of the (improperly singular at `s = t`) gradient-Duhamel kernel
integral that absorbs the `(t−s)^{−1/2}` semigroup-gradient blow-up. -/
theorem integral_sub_rpow_neg_half {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, (t - s) ^ (-(1/2) : ℝ)) = 2 * Real.sqrt t := by
  have _ := ht
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1/2) : ℝ)) t]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1/2)))]
  have hexp : (-(1/2) : ℝ) + 1 = 1/2 := by norm_num
  rw [hexp, Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0), sub_zero,
    Real.sqrt_eq_rpow]
  rw [div_eq_iff (by norm_num : (1/2 : ℝ) ≠ 0)]
  ring
/-- **`(t−s)^{−1/2}` is interval-integrable on `[0,t]`** (`−1 < −1/2`, via
`intervalIntegrable_rpow'` composed with `s ↦ t − s`). -/
theorem intervalIntegrable_sub_rpow_neg_half (t : ℝ) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1/2) : ℝ)) volume 0 t := by
  have h0 : IntervalIntegrable (fun x : ℝ => x ^ (-(1/2) : ℝ)) volume 0 t :=
    intervalIntegrable_rpow' (by norm_num)
  have h := (h0.comp_sub_left t).symm
  simpa using h
/-- **Atom D — gradient-Duhamel sup bound (divergence form).**  For a source path
`q` bounded by `Cq`, the divergence-form gradient-Duhamel integral
`∫₀ᵗ ∂ₓS(t−s) q(s) ds` (with `∂ₓ` INSIDE `S`, so no Leibniz interchange) is
bounded uniformly in `t ≤ T` by `Cgrad·2√T·Cq`.  The singular `(t−s)^{−1/2}`
per-slice gradient (T1) is integrated by `∫₀ᵗ (t−s)^{−1/2} ds = 2√t ≤ 2√T`.

The gradient-field interval-integrability `hg_int` is a named regularity
prerequisite (it follows from continuity of the mild path; discharged
separately, à la T2's `hGrad_int`) — NOT the conclusion: the analytic content
is the `√T` absorption proved here. -/
theorem gradDuhamel_sup_bound
    {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) {q : ℝ → ℝ → ℝ}
    (hq_int : ∀ s, Integrable (q s) (intervalMeasure 1))
    {Cq : ℝ} (hCq : 0 ≤ Cq) (hq_sup : ∀ s y, |q s y| ≤ Cq) (x : ℝ)
    (hg_int : IntervalIntegrable
      (fun s : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (q s) z) x) volume 0 t) :
    |∫ s in (0:ℝ)..t, deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (q s) z) x|
      ≤ heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * Cq := by
  set Cg := heatGradientLinftyLinftyConstant with hCgdef
  have hCgnn : 0 ≤ Cg := heatGradientLinftyLinftyConstant_nonneg
  -- per-slice pointwise gradient bound on `s < t`.
  have hptw : ∀ s, 0 ≤ s → s < t →
      |deriv (fun z : ℝ => intervalFullSemigroupOperator (t - s) (q s) z) x|
        ≤ Cg * Cq * (t - s) ^ (-(1/2) : ℝ) := by
    intro s hs0 hst
    have h := intervalFullCoupledDuhamel_grad_integrand_pointwise_bound
      hs0 hst (hq_int s) hCq (hq_sup s) x
    calc |deriv (fun z : ℝ => intervalFullSemigroupOperator (t - s) (q s) z) x|
        ≤ Cg * (t - s) ^ (-(1/2) : ℝ) * Cq := h
      _ = Cg * Cq * (t - s) ^ (-(1/2) : ℝ) := by ring
  -- the dominating integrand.
  have hdom_int : IntervalIntegrable
      (fun s : ℝ => Cg * Cq * (t - s) ^ (-(1/2) : ℝ)) volume 0 t :=
    ((intervalIntegrable_sub_rpow_neg_half t).const_mul (Cg * Cq))
  -- a.e. domination of `|g|` on `[0,t]` (the bound holds for `s < t`; `{t}` null).
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  have hae : (fun s : ℝ => |deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (q s) z) x|)
      ≤ᵐ[volume.restrict (Set.Icc 0 t)]
      (fun s : ℝ => Cg * Cq * (t - s) ^ (-(1/2) : ℝ)) := by
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hne] with s hs_ne hs_mem
    exact hptw s hs_mem.1 (lt_of_le_of_ne hs_mem.2 hs_ne)
  calc |∫ s in (0:ℝ)..t, deriv
          (fun z : ℝ => intervalFullSemigroupOperator (t - s) (q s) z) x|
      ≤ ∫ s in (0:ℝ)..t, |deriv
          (fun z : ℝ => intervalFullSemigroupOperator (t - s) (q s) z) x| :=
        intervalIntegral.abs_integral_le_integral_abs ht.le
    _ ≤ ∫ s in (0:ℝ)..t, Cg * Cq * (t - s) ^ (-(1/2) : ℝ) :=
        intervalIntegral.integral_mono_ae_restrict ht.le hg_int.abs hdom_int hae
    _ = Cg * Cq * (2 * Real.sqrt t) := by
        rw [intervalIntegral.integral_const_mul, integral_sub_rpow_neg_half ht.le]
    _ ≤ Cg * (2 * Real.sqrt T) * Cq := by
        have hsqrt : Real.sqrt t ≤ Real.sqrt T := Real.sqrt_le_sqrt htT
        have hsqT : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
        nlinarith [hCgnn, hCq, Real.sqrt_nonneg t, hsqrt, mul_nonneg hCgnn hCq]
/-- **Atom D — value-Duhamel sup bound.**  For a source path `r` bounded by `Cr`,
the value-Duhamel integral `∫₀ᵗ S(t−s) r(s) ds` is bounded by `T·Cr`.  The
non-singular per-slice value (semigroup `L∞`-contraction
`intervalFullSemigroupOperator_Linfty_bound`, `|S(τ)f| ≤ Cr`) integrates against
the length `t ≤ T`.  `hr_int` is the (continuity-derivable) integrability
prerequisite. -/
theorem valueDuhamel_sup_bound
    {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) {r : ℝ → ℝ → ℝ}
    {Cr : ℝ} (hCr : 0 ≤ Cr) (hr_sup : ∀ s y, |r s y| ≤ Cr) (x : ℝ)
    (hr_int : IntervalIntegrable
      (fun s : ℝ => intervalFullSemigroupOperator (t - s) (r s) x) volume 0 t) :
    |∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s) (r s) x| ≤ T * Cr := by
  have hptw : ∀ s, 0 ≤ s → s < t →
      |intervalFullSemigroupOperator (t - s) (r s) x| ≤ Cr := fun s _ hst =>
    intervalFullSemigroupOperator_Linfty_bound (sub_pos.mpr hst) hCr (hr_sup s) x
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  have hae : (fun s : ℝ => |intervalFullSemigroupOperator (t - s) (r s) x|)
      ≤ᵐ[volume.restrict (Set.Icc 0 t)] (fun _ : ℝ => Cr) := by
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hne] with s hs_ne hs_mem
    exact hptw s hs_mem.1 (lt_of_le_of_ne hs_mem.2 hs_ne)
  calc |∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s) (r s) x|
      ≤ ∫ s in (0:ℝ)..t, |intervalFullSemigroupOperator (t - s) (r s) x| :=
        intervalIntegral.abs_integral_le_integral_abs ht.le
    _ ≤ ∫ _s in (0:ℝ)..t, Cr :=
        intervalIntegral.integral_mono_ae_restrict ht.le hr_int.abs
          (_root_.intervalIntegrable_const) hae
    _ = t * Cr := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ T * Cr := by gcongr
/-- **Semigroup linearity.**  `S(τ)(f − g) = S(τ)f − S(τ)g` (the operator is
`∫ K·(·)`, so this is `integral_sub` once the kernel-weighted integrands are
integrable). -/
theorem intervalFullSemigroupOperator_sub {τ x : ℝ} {f g : ℝ → ℝ}
    (hf : Integrable (fun y => intervalNeumannFullKernel τ x y * f y) (intervalMeasure 1))
    (hg : Integrable (fun y => intervalNeumannFullKernel τ x y * g y) (intervalMeasure 1)) :
    intervalFullSemigroupOperator τ (fun y => f y - g y) x
      = intervalFullSemigroupOperator τ f x - intervalFullSemigroupOperator τ g x := by
  unfold intervalFullSemigroupOperator
  have hpt : (fun y => intervalNeumannFullKernel τ x y * (f y - g y))
      = (fun y => intervalNeumannFullKernel τ x y * f y
          - intervalNeumannFullKernel τ x y * g y) := by
    funext y; ring
  rw [hpt, MeasureTheory.integral_sub hf hg]
end Chemotaxis.IntervalGradDuhamelBound
end
end


