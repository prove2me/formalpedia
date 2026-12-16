-- Prove2me | Definitions.hex_26.hex_4c.Def_Chemotaxis_Paper1_WholeLineCauchySemigroupRestart
-- name    : Chemotaxis_Paper1_WholeLineCauchySemigroupRestart
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:39:14.922971+00:00
-- url     : https://prove2.me/theorems/264cb32c-5a2c-5219-85eb-5eae8eaf7a6a
-- title:
--   Whole-line heat flow and Duhamel restart
-- statement:
--   For $t,s>0$, the Gaussian heat kernels satisfy $G_t*G_s=G_{t+s}$ on $\mathbb R$. The ordinary heat flow and the modified heat flow $S_t f=e^{-t}G_t*f$ both satisfy the addition law on bounded continuous data. The modified flow also satisfies this law on the space of bounded uniformly continuous functions. At each positive time it defines a continuous linear operator on that space and commutes with interval integration of interval-integrable histories. Writing $D_s f=e^{-s}(\partial_xG_s)*f$, the identity $S_tD_sf=D_{t+s}f$ holds for bounded continuously differentiable data with bounded derivative under the stated integration-by-parts hypotheses. The corresponding identity on bounded uniformly continuous data requires a bounded continuous first derivative but does not require global integrability of the datum.
--
--   For restart time $t>0$ and increment $h>0$, the reaction and divergence histories satisfy
--   $$
--   H(t+h)=S_hH(t)+\int_t^{t+h}Q_{t+h-s}F(s)\,ds,
--   $$
--   where $Q$ is $S$ for the reaction source and $D$ for the flux source. The divergence identity requires bounded continuously differentiable flux slices with bounded spatial derivative for source times in $(0,t]$. Under the stated parameter and Hölder restrictions, the canonical physical fixed point supplies these slice conditions for $0<t\le T$. The identities express the earlier contribution as heat evolution of the history at the restart time and retain only the later source integral.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchySemigroupRestart.lean, lines 22-514, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_be.hex_1a.Def_Chemotaxis_Paper1_WholeLineCauchyC2Bootstrap
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
 theorem heatKernel_convolution_coeff
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (1 / Real.sqrt (4 * Real.pi * t)) *
        (1 / Real.sqrt (4 * Real.pi * s)) *
        Real.sqrt (Real.pi / ((t + s) / (4 * t * s))) =
      1 / Real.sqrt (4 * Real.pi * (t + s)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hts : 0 < t + s := add_pos ht hs
  have h1 : 0 < Real.sqrt (4 * Real.pi * t) :=
    Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt (4 * Real.pi * s) :=
    Real.sqrt_pos.mpr (by positivity)
  have h3 : 0 < Real.sqrt (Real.pi / ((t + s) / (4 * t * s))) :=
    Real.sqrt_pos.mpr (by positivity)
  have h4 : 0 < Real.sqrt (4 * Real.pi * (t + s)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsq :
      ((1 / Real.sqrt (4 * Real.pi * t)) *
          (1 / Real.sqrt (4 * Real.pi * s)) *
          Real.sqrt (Real.pi / ((t + s) / (4 * t * s)))) ^ 2 =
        (1 / Real.sqrt (4 * Real.pi * (t + s))) ^ 2 := by
    field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h4]
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity),
      sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp [ne_of_gt ht, ne_of_gt hs, ne_of_gt hts, ne_of_gt hpi]
  nlinarith [mul_pos (mul_pos (one_div_pos.mpr h1) (one_div_pos.mpr h2)) h3,
    one_div_pos.mpr h4]
/-- Convolution of two implemented whole-line heat kernels. -/
theorem heatKernel_convolution_add
    {t s x z : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (∫ y : ℝ, heatKernel t (x - y) * heatKernel s (y - z)) =
      heatKernel (t + s) (x - z) := by
  have hts : 0 < t + s := add_pos ht hs
  let b : ℝ := (t + s) / (4 * t * s)
  let m : ℝ := (s * x + t * z) / (t + s)
  have hb : 0 < b := by dsimp [b]; positivity
  have hquad : ∀ y : ℝ,
      -(x - y) ^ 2 / (4 * t) + -(y - z) ^ 2 / (4 * s) =
        -(x - z) ^ 2 / (4 * (t + s)) - b * (y - m) ^ 2 := by
    intro y
    dsimp [b, m]
    field_simp [ne_of_gt ht, ne_of_gt hs, ne_of_gt hts]
    ring
  let c : ℝ :=
    (1 / Real.sqrt (4 * Real.pi * t)) *
      (1 / Real.sqrt (4 * Real.pi * s)) *
      Real.exp (-(x - z) ^ 2 / (4 * (t + s)))
  have hint :
      (∫ y : ℝ, Real.exp (-b * (y - m) ^ 2)) =
        Real.sqrt (Real.pi / b) := by
    calc
      (∫ y : ℝ, Real.exp (-b * (y - m) ^ 2)) =
          ∫ y : ℝ, Real.exp (-b * y ^ 2) := by
        change (∫ y : ℝ,
          (fun q : ℝ => Real.exp (-b * q ^ 2)) (y - m)) = _
        rw [integral_sub_right_eq_self
          (fun q : ℝ => Real.exp (-b * q ^ 2)) m]
      _ = Real.sqrt (Real.pi / b) := integral_gaussian b
  have hcoeff :
      (1 / Real.sqrt (4 * Real.pi * t)) *
          (1 / Real.sqrt (4 * Real.pi * s)) *
          Real.sqrt (Real.pi / b) =
        1 / Real.sqrt (4 * Real.pi * (t + s)) := by
    simpa [b] using heatKernel_convolution_coeff ht hs
  have hintegrand : ∀ y : ℝ,
      heatKernel t (x - y) * heatKernel s (y - z) =
        c * Real.exp (-b * (y - m) ^ 2) := by
    intro y
    unfold heatKernel
    rw [show
      1 / Real.sqrt (4 * Real.pi * t) *
            Real.exp (-(x - y) ^ 2 / (4 * t)) *
          (1 / Real.sqrt (4 * Real.pi * s) *
            Real.exp (-(y - z) ^ 2 / (4 * s))) =
        (1 / Real.sqrt (4 * Real.pi * t)) *
          (1 / Real.sqrt (4 * Real.pi * s)) *
          (Real.exp (-(x - y) ^ 2 / (4 * t)) *
            Real.exp (-(y - z) ^ 2 / (4 * s))) by ring]
    rw [← Real.exp_add, hquad y]
    rw [show -(x - z) ^ 2 / (4 * (t + s)) - b * (y - m) ^ 2 =
      -(x - z) ^ 2 / (4 * (t + s)) + (-b * (y - m) ^ 2) by ring,
      Real.exp_add]
    dsimp [c]
    ring
  calc
    (∫ y : ℝ, heatKernel t (x - y) * heatKernel s (y - z)) =
        ∫ y : ℝ, c * Real.exp (-b * (y - m) ^ 2) := by
      apply integral_congr_ae
      filter_upwards with y
      exact hintegrand y
    _ = c * Real.sqrt (Real.pi / b) := by
      rw [integral_const_mul, hint]
    _ = heatKernel (t + s) (x - z) := by
      unfold heatKernel
      rw [← hcoeff]
      dsimp [c]
      ring
/-- The implemented heat semigroup satisfies the addition law on bounded
continuous data. -/
theorem heatSemigroup_add_time
    {f : ℝ → ℝ} {M t s x : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (hfcont : Continuous f) (hf : ∀ z, |f z| ≤ M) :
    heatSemigroup t (heatSemigroup s f) x =
      heatSemigroup (t + s) f x := by
  have hts : 0 < t + s := add_pos ht hs
  let J : ℝ × ℝ → ℝ := fun q =>
    heatKernel t (x - q.1) * heatKernel s (q.1 - q.2) * f q.2
  have hJmeas : AEStronglyMeasurable J (volume.prod volume) := by
    apply Continuous.aestronglyMeasurable
    dsimp [J]
    unfold heatKernel
    fun_prop
  have hJint : Integrable J (volume.prod volume) := by
    refine (integrable_prod_iff' hJmeas).2 ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun z => by
        have hbound : ∀ y,
            |heatKernel s (y - z) * f z| ≤
              (1 / Real.sqrt (4 * Real.pi * s)) * |f z| := by
          intro y
          rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hs _)]
          exact mul_le_mul_of_nonneg_right
            (heatKernel_pointwise_bound hs _) (abs_nonneg _)
        have hmeas : AEStronglyMeasurable
            (fun y : ℝ => heatKernel s (y - z) * f z) volume := by
          apply Continuous.aestronglyMeasurable
          unfold heatKernel
          fun_prop
        simpa [J, mul_assoc] using heatKernel_mul_bounded_integrable
          ht x hbound hmeas
    · have heq :
          (fun z : ℝ => ∫ y : ℝ, ‖J (y, z)‖) =
            fun z : ℝ => |f z| * heatKernel (t + s) (x - z) := by
          funext z
          calc
            (∫ y : ℝ, ‖J (y, z)‖) =
                ∫ y : ℝ,
                  |f z| * (heatKernel t (x - y) * heatKernel s (y - z)) := by
              apply integral_congr_ae
              filter_upwards with y
              rw [Real.norm_eq_abs]
              dsimp [J]
              rw [abs_mul, abs_mul,
                abs_of_nonneg (heatKernel_nonneg ht _),
                abs_of_nonneg (heatKernel_nonneg hs _)]
              ring
            _ = |f z| *
                (∫ y : ℝ,
                  heatKernel t (x - y) * heatKernel s (y - z)) := by
              rw [integral_const_mul]
            _ = |f z| * heatKernel (t + s) (x - z) := by
              rw [heatKernel_convolution_add ht hs]
      rw [heq]
      simpa [mul_comm] using heatKernel_mul_bounded_integrable hts x
        (fun z => by simpa using hf z) hfcont.abs.aestronglyMeasurable
  unfold heatSemigroup
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun y z : ℝ => J (y, z)) hJint
  rw [show (∫ y : ℝ, heatKernel t (x - y) *
      (∫ z : ℝ, heatKernel s (y - z) * f z)) =
      ∫ y : ℝ, ∫ z : ℝ, J (y, z) by
    apply integral_congr_ae
    filter_upwards with y
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp [J]
    ring]
  rw [hswap]
  apply integral_congr_ae
  filter_upwards with z
  have hz : (∫ y : ℝ, J (y, z)) =
      heatKernel (t + s) (x - z) * f z := by
    dsimp [J]
    rw [integral_mul_const, heatKernel_convolution_add ht hs]
  rw [hz]
/-- Addition law for the modified semigroup generated by `Delta-I`. -/
theorem wholeLineCauchyHeatOp_add_time
    {f : ℝ → ℝ} {M t s x : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (hfcont : Continuous f) (hf : ∀ z, |f z| ≤ M) :
    wholeLineCauchyHeatOp t (wholeLineCauchyHeatOp s f) x =
      wholeLineCauchyHeatOp (t + s) f x := by
  unfold wholeLineCauchyHeatOp modifiedSemigroup
  rw [heatSemigroup_const_mul, heatSemigroup_add_time ht hs hfcont hf]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring
/-- The modified heat flow satisfies the addition law in the actual BUC phase
space. -/
theorem wholeLineCauchyHeatBUCTotal_add_time
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (u : WholeLineBUC) :
    wholeLineCauchyHeatBUCTotal t
        (wholeLineCauchyHeatBUCTotal s u) =
      wholeLineCauchyHeatBUCTotal (t + s) u := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  simp only [wholeLineCauchyHeatBUCTotal, dif_pos ht, dif_pos hs,
    dif_pos (add_pos ht hs), wholeLineCauchyHeatBUC_apply]
  have hsfun :
      ((wholeLineCauchyHeatBUC s hs u).1 : ℝ → ℝ) =
        wholeLineCauchyHeatOp s u.1 := by
    funext z
    exact wholeLineCauchyHeatBUC_apply s hs u z
  rw [hsfun]
  exact wholeLineCauchyHeatOp_add_time ht hs u.1.continuous
    (fun z => by
      simpa [Real.norm_eq_abs] using u.1.norm_coe_le_norm z)
/-- Applying the modified heat flow after a gradient flow adds the two
positive times.  The integration-by-parts input is stated explicitly because
the source need not be globally integrable. -/
theorem wholeLineCauchyHeatOp_comp_heatGradOp
    {f : ℝ → ℝ} {t s x C D : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdcont : Continuous (deriv f)) :
    wholeLineCauchyHeatOp t
        (fun y => wholeLineCauchyHeatGradOp s f y) x =
      wholeLineCauchyHeatGradOp (t + s) f x := by
  have hsfun :
      (fun y => wholeLineCauchyHeatGradOp s f y) =
        wholeLineCauchyHeatOp s (deriv f) := by
    funext y
    exact wholeLineCauchyHeatGradOp_eq_heatOp_deriv
      hs hf hfd hfderiv hfdcont
  rw [hsfun, wholeLineCauchyHeatOp_add_time ht hs hfdcont hfd]
  exact (wholeLineCauchyHeatGradOp_eq_heatOp_deriv
    (add_pos ht hs) hf hfd hfderiv hfdcont).symm
/-- The positive-time modified heat flow as a continuous linear operator on
the BUC phase space. -/
def wholeLineCauchyHeatBUCCLM (t : ℝ) (ht : 0 < t) :
    WholeLineBUC →L[ℝ] WholeLineBUC :=
  kernelConvBUCCLM (wholeLineModifiedHeatKernel_continuous ht)
    (wholeLineModifiedHeatKernel_integrable ht)
@[simp] theorem wholeLineCauchyHeatBUCCLM_apply
    (t : ℝ) (ht : 0 < t) (u : WholeLineBUC) :
    wholeLineCauchyHeatBUCCLM t ht u = wholeLineCauchyHeatBUC t ht u := by
  rfl
/-- Positive modified heat flow commutes with BUC-valued interval
integration. -/
theorem wholeLineCauchyHeatBUCTotal_intervalIntegral
    {t a b : ℝ} (ht : 0 < t) {F : ℝ → WholeLineBUC}
    (hF : IntervalIntegrable F volume a b) :
    wholeLineCauchyHeatBUCTotal t (∫ s in a..b, F s) =
      ∫ s in a..b, wholeLineCauchyHeatBUCTotal t (F s) := by
  simp only [wholeLineCauchyHeatBUCTotal, dif_pos ht]
  change wholeLineCauchyHeatBUCCLM t ht (∫ s in a..b, F s) =
    ∫ s in a..b, wholeLineCauchyHeatBUCCLM t ht (F s)
  have hcomm :
      (∫ s in a..b, wholeLineCauchyHeatBUCCLM t ht (F s)) =
        wholeLineCauchyHeatBUCCLM t ht (∫ s in a..b, F s) :=
    @ContinuousLinearMap.intervalIntegral_comp_comm
      ℝ WholeLineBUC WholeLineBUC
      WholeLineBUC.normedAddCommGroup inferInstance
      a b volume F
      inferInstance inferInstance WholeLineBUC.normedAddCommGroup
      inferInstance inferInstance
      wholeLineBUCMetricCompleteSpace wholeLineBUCMetricCompleteSpace
      (wholeLineCauchyHeatBUCCLM t ht) hF
  exact hcomm.symm
/-- BUC form of the heat-after-gradient cocycle for a bounded `C1` source. -/
theorem wholeLineCauchyHeatBUCTotal_comp_heatGradientBUCTotal
    {t s D : ℝ} (ht : 0 < t) (hs : 0 < s)
    (f : WholeLineBUC)
    (hfd : ∀ y, |deriv f.1 y| ≤ D)
    (hfderiv : ∀ y, HasDerivAt f.1 (deriv f.1 y) y)
    (hfdcont : Continuous (deriv f.1)) :
    wholeLineCauchyHeatBUCTotal t
        (wholeLineCauchyHeatGradientBUCTotal s f) =
      wholeLineCauchyHeatGradientBUCTotal (t + s) f := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  simp only [wholeLineCauchyHeatBUCTotal,
    wholeLineCauchyHeatGradientBUCTotal, dif_pos ht, dif_pos hs,
    dif_pos (add_pos ht hs), wholeLineCauchyHeatBUC_apply,
    wholeLineCauchyHeatGradientBUC_apply]
  have hsfun :
      ((wholeLineCauchyHeatGradientBUC s hs f).1 : ℝ → ℝ) =
        fun y => wholeLineCauchyHeatGradOp s f.1 y := by
    funext y
    exact wholeLineCauchyHeatGradientBUC_apply s hs f y
  rw [hsfun]
  exact wholeLineCauchyHeatOp_comp_heatGradOp ht hs
    (fun y => by
      simpa [Real.norm_eq_abs] using f.1.norm_coe_le_norm y)
    hfd hfderiv hfdcont
/-- Restart identity for the BUC-valued reaction Duhamel history. -/
theorem wholeLineCauchyValueDuhamelBUC_restart
    (p : CMParams) {M T t h : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (ht : 0 < t) (hh : 0 < h) :
    wholeLineCauchyValueDuhamelBUC p hM hT U (t + h) =
      wholeLineCauchyHeatBUCTotal h
          (wholeLineCauchyValueDuhamelBUC p hM hT U t) +
        ∫ s in t..(t + h),
          wholeLineCauchyValueBUCIntegrand p hM hT U (t + h) s := by
  let G : ℝ → WholeLineBUC :=
    wholeLineCauchyValueBUCIntegrand p hM hT U (t + h)
  let H : ℝ → WholeLineBUC :=
    wholeLineCauchyValueBUCIntegrand p hM hT U t
  have hth : 0 ≤ t + h := (add_pos ht hh).le
  have hGfull : IntervalIntegrable G volume 0 (t + h) := by
    exact wholeLineCauchyValueBUCIntegrand_intervalIntegrable
      p hM hT U hth
  have hGold : IntervalIntegrable G volume 0 t := by
    apply hGfull.mono_set
    rw [Set.uIcc_of_le ht.le, Set.uIcc_of_le hth]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hGrecent : IntervalIntegrable G volume t (t + h) := by
    apply hGfull.mono_set
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hh.le), Set.uIcc_of_le hth]
    exact Set.Icc_subset_Icc_left ht.le
  have hHint : IntervalIntegrable H volume 0 t := by
    exact wholeLineCauchyValueBUCIntegrand_intervalIntegrable
      p hM hT U ht.le
  have hold : (∫ s in (0 : ℝ)..t, G s) =
      wholeLineCauchyHeatBUCTotal h (∫ s in (0 : ℝ)..t, H s) := by
    rw [wholeLineCauchyHeatBUCTotal_intervalIntegral hh hHint]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume t] with s hst hs
    rw [Set.uIoc_of_le ht.le] at hs
    have hstlt : s < t := lt_of_le_of_ne hs.2 hst
    dsimp [G, H, wholeLineCauchyValueBUCIntegrand]
    rw [show t + h - s = h + (t - s) by ring]
    exact (wholeLineCauchyHeatBUCTotal_add_time
      hh (sub_pos.mpr hstlt)
        (wholeLineCauchyReactionSourceTrajectory p hM hT U s)).symm
  unfold wholeLineCauchyValueDuhamelBUC
  change (∫ s in (0 : ℝ)..(t + h), G s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hGold hGrecent]
  rw [hold]
/-- Restart identity for the BUC-valued divergence Duhamel history.  Spatial
`C1` data for the flux source are exactly what transfers the gradient through
the old heat history. -/
theorem wholeLineCauchyGradientDuhamelBUC_restart
    (p : CMParams) {M T t h : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (ht : 0 < t) (hh : 0 < h)
    (hFderiv : ∀ s ∈ Set.Ioc (0 : ℝ) t, ∀ y,
      HasDerivAt
        (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1
        (deriv (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1 y) y)
    (hFderiv_cont : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      Continuous
        (deriv (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1))
    (hFderiv_bound : ∀ s ∈ Set.Ioc (0 : ℝ) t, ∃ D : ℝ, ∀ y,
      |deriv (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1 y| ≤ D) :
    wholeLineCauchyGradientDuhamelBUC p hM hT U (t + h) =
      wholeLineCauchyHeatBUCTotal h
          (wholeLineCauchyGradientDuhamelBUC p hM hT U t) +
        ∫ s in t..(t + h),
          wholeLineCauchyGradientBUCIntegrand p hM hT U (t + h) s := by
  let G : ℝ → WholeLineBUC :=
    wholeLineCauchyGradientBUCIntegrand p hM hT U (t + h)
  let H : ℝ → WholeLineBUC :=
    wholeLineCauchyGradientBUCIntegrand p hM hT U t
  have hth : 0 ≤ t + h := (add_pos ht hh).le
  have hGfull : IntervalIntegrable G volume 0 (t + h) := by
    exact wholeLineCauchyGradientBUCIntegrand_intervalIntegrable
      p hM hT U hth
  have hGold : IntervalIntegrable G volume 0 t := by
    apply hGfull.mono_set
    rw [Set.uIcc_of_le ht.le, Set.uIcc_of_le hth]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hGrecent : IntervalIntegrable G volume t (t + h) := by
    apply hGfull.mono_set
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hh.le), Set.uIcc_of_le hth]
    exact Set.Icc_subset_Icc_left ht.le
  have hHint : IntervalIntegrable H volume 0 t := by
    exact wholeLineCauchyGradientBUCIntegrand_intervalIntegrable
      p hM hT U ht.le
  have hold : (∫ s in (0 : ℝ)..t, G s) =
      wholeLineCauchyHeatBUCTotal h (∫ s in (0 : ℝ)..t, H s) := by
    rw [wholeLineCauchyHeatBUCTotal_intervalIntegral hh hHint]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume t] with s hst hs
    rw [Set.uIoc_of_le ht.le] at hs
    have hstlt : s < t := lt_of_le_of_ne hs.2 hst
    obtain ⟨D, hD⟩ := hFderiv_bound s ⟨hs.1, hstlt.le⟩
    dsimp [G, H, wholeLineCauchyGradientBUCIntegrand]
    rw [show t + h - s = h + (t - s) by ring]
    exact (wholeLineCauchyHeatBUCTotal_comp_heatGradientBUCTotal
      hh (sub_pos.mpr hstlt)
      (wholeLineCauchyFluxSourceTrajectory p hM hT U s)
      hD (hFderiv s ⟨hs.1, hstlt.le⟩)
        (hFderiv_cont s ⟨hs.1, hstlt.le⟩)).symm
  unfold wholeLineCauchyGradientDuhamelBUC
  change (∫ s in (0 : ℝ)..(t + h), G s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hGold hGrecent]
  rw [hold]
/-- The physical fixed-point flux supplies exactly the bounded `C1` slice
data consumed by the divergence restart identity. -/
theorem wholeLineCauchyFluxSourceTrajectory_restartC1Data_positive
    (p : CMParams) {M T theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (z : Set.Icc (0 : ℝ) T) (hz : 0 < z.1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let F := (wholeLineCauchyFluxSourceTrajectory p hM hT U z.1).1
    (∀ x, HasDerivAt F (deriv F x) x) ∧
      Continuous (deriv F) ∧
      ∃ D : ℝ, ∀ x, |deriv F x| ≤ D := by
  dsimp only
  let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let F := (wholeLineCauchyFluxSourceTrajectory p hM hT U z.1).1
  have hhas : ∀ x, HasDerivAt F (deriv F x) x := by
    intro x
    have hraw := wholeLineCauchyFluxSourceTrajectory_slice_hasDerivAt_positive
      p hM hT u₀ hsmall z hz hstrip x
    simpa [U, F] using hraw.differentiableAt.hasDerivAt
  rcases wholeLineCauchyFluxSourceTrajectory_slice_deriv_holder_positive
      p hM hT u₀ hsmall z hz htheta0 htheta1 heta0 heta1 hrel hstrip with
    ⟨rho, H, hrho0, _hrho1, hH, hholder⟩
  have hcont : Continuous (deriv F) := by
    apply wholeLineContinuous_of_holder hrho0 hH
    simpa [U, F] using hholder
  let C : ℝ := M ^ p.m * M ^ p.γ
  have hFbound : ∀ x, |F x| ≤ C := by
    intro x
    calc
      |F x| ≤ ‖wholeLineCauchyFluxSourceTrajectory p hM hT U z.1‖ :=
        WholeLineBUC.abs_apply_le_norm _ _
      _ ≤ C := by
        exact wholeLineCauchyTruncatedFluxBUC_norm_le p hM
          (wholeLineBUCTrajectoryExtend hT U z.1)
  have hderivBound : ∀ x, |deriv F x| ≤ H + 2 * C := by
    apply deriv_abs_le_of_bounded_of_deriv_holder hH hrho0 hFbound
      (fun x => (hhas x).differentiableAt)
    simpa [U, F] using hholder
  exact ⟨hhas, hcont, H + 2 * C, hderivBound⟩
/-- The divergence restart identity specialized to the canonical physical
fixed point.  All spatial `C1` hypotheses are discharged internally. -/
theorem wholeLineCauchyGradientDuhamelBUC_restart_fixedPoint
    (p : CMParams) {M T t h theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (ht : 0 < t) (htT : t ≤ T) (hh : 0 < h)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    wholeLineCauchyGradientDuhamelBUC p hM hT U (t + h) =
      wholeLineCauchyHeatBUCTotal h
          (wholeLineCauchyGradientDuhamelBUC p hM hT U t) +
        ∫ s in t..(t + h),
          wholeLineCauchyGradientBUCIntegrand p hM hT U (t + h) s := by
  dsimp only
  let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  apply wholeLineCauchyGradientDuhamelBUC_restart
    p hM hT U ht hh
  · intro s hs y
    let z : Set.Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2.trans htT⟩
    exact (wholeLineCauchyFluxSourceTrajectory_restartC1Data_positive
      p hM hT u₀ hsmall z hs.1 htheta0 htheta1 heta0 heta1 hrel
        (hstrip z)).1 y
  · intro s hs
    let z : Set.Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2.trans htT⟩
    exact (wholeLineCauchyFluxSourceTrajectory_restartC1Data_positive
      p hM hT u₀ hsmall z hs.1 htheta0 htheta1 heta0 heta1 hrel
        (hstrip z)).2.1
  · intro s hs
    let z : Set.Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2.trans htT⟩
    exact (wholeLineCauchyFluxSourceTrajectory_restartC1Data_positive
      p hM hT u₀ hsmall z hs.1 htheta0 htheta1 heta0 heta1 hrel
        (hstrip z)).2.2
end Chemotaxis.Paper1
end
end


