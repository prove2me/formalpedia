-- Prove2me | Definitions.hex_80.hex_f6.Def_Chemotaxis_Paper1_WaveRotheC1
-- name    : Chemotaxis_Paper1_WaveRotheC1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:07.190687+00:00
-- url     : https://prove2.me/theorems/80f6d907-7cef-5069-b7c0-f81b33a79a5f
-- title:
--   Weighted Green tails and uniform derivative control
-- statement:
--   Let $H$ be a real-valued source on $\mathbb R$ with $|H(y)|\le B$ for every $y\in\mathbb R$. For $r>0$, assume $e^{-ry}H(y)$ is integrable on $(x,\infty)$ for every $x\in\mathbb R$. For $r<0$, assume it is integrable on $(-\infty,x]$ for every $x\in\mathbb R$. The corresponding estimates hold at every base point $x$.
--   $$
--   \begin{aligned}
--   r e^{rx}\left|\int_x^\infty e^{-ry}H(y)\,dy\right|&\le B &&(r>0),\\
--   (-r)e^{rx}\left|\int_{-\infty}^x e^{-ry}H(y)\,dy\right|&\le B &&(r<0).
--   \end{aligned}
--   $$
--   For $\lambda>0$, assume the two weighted tails for the positive and negative Green roots at wave speed $c$ are integrable at every base point. The differentiated Green convolution is then bounded in absolute value by $2B/\delta$ at every point, where $\delta$ is the separation of the Green roots. In particular, if an implicit step is represented by the Green convolution of a cross-source satisfying these assumptions, its derivative has the same bound. A separate auxiliary result states that a locally uniform limit of continuous profiles on $\mathbb R$ is continuous.
--
--   The tail estimates yield the derivative bound for a convolution step, while the limit result supplies continuity for a locally uniform Rothe limit.
-- source:
--   Chemotaxis/Paper1/WaveRotheC1.lean, lines 59-408, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_8f.hex_8c.Def_Chemotaxis_Paper1_WaveGreenIdentity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- **Tail bound (upper).** For `r > 0` and `|H| ≤ B`, the upper tail obeys
`r·e^{r x}·|∫_x^∞ e^{−r y}H| ≤ B`.  The `e^{r x}` from the kernel split cancels
the `e^{−r x}` produced by integrating `e^{−r y}` over `(x,∞)`. -/
theorem tailHi_weighted_abs_le {r B : ℝ} (hr : 0 < r) {H : ℝ → ℝ}
    (hHint : ∀ x, IntegrableOn (gWeight r H) (Ioi x)) (hB : ∀ y, |H y| ≤ B)
    (x : ℝ) :
    r * Real.exp (r * x) * |tailHi r H x| ≤ B := by
  have hBnn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hexp_int : IntegrableOn (fun y => B * Real.exp (-r * y)) (Ioi x) :=
    ((integrableOn_exp_mul_Ioi (a := -r) (by linarith) x).const_mul B)
  -- |∫ gWeight| ≤ ∫ |gWeight| ≤ ∫ B e^{-r y}
  have hstep1 : |tailHi r H x| ≤ ∫ y in Ioi x, |gWeight r H y| := by
    rw [tailHi]
    have := norm_integral_le_integral_norm
      (μ := (volume : Measure ℝ).restrict (Ioi x)) (gWeight r H)
    simpa [Real.norm_eq_abs] using this
  have hptbd : ∀ y ∈ Ioi x, |gWeight r H y| ≤ B * Real.exp (-r * y) := by
    intro y _
    rw [gWeight, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-r * y) * |H y|
        ≤ Real.exp (-r * y) * B :=
          mul_le_mul_of_nonneg_left (hB y) (Real.exp_pos _).le
      _ = B * Real.exp (-r * y) := by ring
  have hstep2 : (∫ y in Ioi x, |gWeight r H y|) ≤ ∫ y in Ioi x, B * Real.exp (-r * y) :=
    setIntegral_mono_on ((hHint x).abs) hexp_int measurableSet_Ioi hptbd
  have hval : (∫ y in Ioi x, B * Real.exp (-r * y))
      = B * Real.exp (-r * x) / r := by
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -r) (by linarith) x]
    have hrne : r ≠ 0 := ne_of_gt hr
    field_simp
  have htail_abs : |tailHi r H x| ≤ B * Real.exp (-r * x) / r :=
    le_trans hstep1 (le_trans hstep2 (le_of_eq hval))
  -- multiply through by r·e^{r x} ≥ 0
  have hmul := mul_le_mul_of_nonneg_left htail_abs
    (by positivity : (0:ℝ) ≤ r * Real.exp (r * x))
  refine le_trans hmul (le_of_eq ?_)
  have hrne : r ≠ 0 := ne_of_gt hr
  have hexp : Real.exp (r * x) * Real.exp (-r * x) = 1 := by
    rw [← Real.exp_add, show r * x + -r * x = 0 from by ring, Real.exp_zero]
  have key : r * Real.exp (r * x) * (B * Real.exp (-r * x) / r)
      = B * (Real.exp (r * x) * Real.exp (-r * x)) := by
    field_simp
  rw [key, hexp, mul_one]
/-- **Tail bound (lower).** For `r < 0` and `|H| ≤ B`, the lower tail obeys
`(−r)·e^{r x}·|∫_{−∞}^x e^{−r y}H| ≤ B`. -/
theorem tailLo_weighted_abs_le {r B : ℝ} (hr : r < 0) {H : ℝ → ℝ}
    (hHint : ∀ x, IntegrableOn (gWeight r H) (Iic x)) (hB : ∀ y, |H y| ≤ B)
    (x : ℝ) :
    (-r) * Real.exp (r * x) * |tailLo r H x| ≤ B := by
  have hBnn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hexp_int : IntegrableOn (fun y => B * Real.exp (-r * y)) (Iic x) :=
    ((integrableOn_exp_mul_Iic (a := -r) (by linarith) x).const_mul B)
  have hstep1 : |tailLo r H x| ≤ ∫ y in Iic x, |gWeight r H y| := by
    rw [tailLo]
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := (volume : Measure ℝ).restrict (Iic x))
        (gWeight r H)
  have hptbd : ∀ y ∈ Iic x, |gWeight r H y| ≤ B * Real.exp (-r * y) := by
    intro y _
    rw [gWeight, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-r * y) * |H y|
        ≤ Real.exp (-r * y) * B :=
          mul_le_mul_of_nonneg_left (hB y) (Real.exp_pos _).le
      _ = B * Real.exp (-r * y) := by ring
  have hstep2 : (∫ y in Iic x, |gWeight r H y|) ≤ ∫ y in Iic x, B * Real.exp (-r * y) :=
    setIntegral_mono_on ((hHint x).abs) hexp_int measurableSet_Iic hptbd
  have hrne : r ≠ 0 := ne_of_lt hr
  have hval : (∫ y in Iic x, B * Real.exp (-r * y))
      = B * Real.exp (-r * x) / (-r) := by
    rw [integral_const_mul, integral_exp_mul_Iic (a := -r) (by linarith) x]
    field_simp
  have htail_abs : |tailLo r H x| ≤ B * Real.exp (-r * x) / (-r) :=
    le_trans hstep1 (le_trans hstep2 (le_of_eq hval))
  have hnr : (0:ℝ) < -r := by linarith
  have hmul := mul_le_mul_of_nonneg_left htail_abs
    (le_of_lt (mul_pos hnr (Real.exp_pos (r * x))))
  refine le_trans hmul (le_of_eq ?_)
  have hnrne : (-r) ≠ 0 := ne_of_gt hnr
  have hexp : Real.exp (r * x) * Real.exp (-r * x) = 1 := by
    rw [← Real.exp_add, show r * x + -r * x = 0 from by ring, Real.exp_zero]
  have key : (-r) * Real.exp (r * x) * (B * Real.exp (-r * x) / (-r))
      = B * (Real.exp (r * x) * Real.exp (-r * x)) := by
    field_simp
  rw [key, hexp, mul_one]
/-- **`greenConvDeriv` sup-bound.**  For a source `H` with `|H| ≤ B` (and the two
weighted tails integrable at every base point), the convolution derivative is
uniformly bounded by `(2/δ)·B`.  Pure algebra of the two tail bounds. -/
theorem greenConvDeriv_abs_le (hlam : 0 < lam) {H : ℝ → ℝ} {B : ℝ}
    (hB : ∀ y, |H y| ≤ B)
    (hHi : ∀ x, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi x))
    (hLo : ∀ x, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic x))
    (x : ℝ) :
    |greenConvDeriv c lam H x| ≤ 2 * (greenDelta c lam)⁻¹ * B := by
  have hrp := greenRootPlus_pos (c := c) hlam
  have hrm := greenRootMinus_neg (c := c) hlam
  have hδ : 0 < (greenDelta c lam)⁻¹ := inv_pos.mpr (greenDelta_pos (c := c) hlam)
  -- the two weighted tails are each ≤ B
  have hHibd := tailHi_weighted_abs_le (r := greenRootPlus c lam) hrp hHi hB x
  have hLobd := tailLo_weighted_abs_le (r := greenRootMinus c lam) hrm hLo hB x
  -- |greenConvDeriv| ≤ (1/δ)(|r₊ e^{r₊x} tailHi| + |r₋ e^{r₋x} tailLo|)
  rw [greenConvDeriv, abs_mul, abs_of_pos hδ]
  have htri : |greenRootPlus c lam * Real.exp (greenRootPlus c lam * x)
        * tailHi (greenRootPlus c lam) H x
      + greenRootMinus c lam * Real.exp (greenRootMinus c lam * x)
        * tailLo (greenRootMinus c lam) H x|
      ≤ B + B := by
    refine le_trans (abs_add_le _ _) ?_
    have hA : |greenRootPlus c lam * Real.exp (greenRootPlus c lam * x)
          * tailHi (greenRootPlus c lam) H x|
        = greenRootPlus c lam * Real.exp (greenRootPlus c lam * x)
            * |tailHi (greenRootPlus c lam) H x| := by
      rw [abs_mul, abs_mul, abs_of_pos hrp, abs_of_pos (Real.exp_pos _), mul_assoc]
    have hBb : |greenRootMinus c lam * Real.exp (greenRootMinus c lam * x)
          * tailLo (greenRootMinus c lam) H x|
        = (-greenRootMinus c lam) * Real.exp (greenRootMinus c lam * x)
            * |tailLo (greenRootMinus c lam) H x| := by
      rw [abs_mul, abs_mul, abs_of_neg hrm, abs_of_pos (Real.exp_pos _), mul_assoc]
    rw [hA, hBb]
    exact add_le_add hHibd hLobd
  calc (greenDelta c lam)⁻¹
        * |greenRootPlus c lam * Real.exp (greenRootPlus c lam * x)
            * tailHi (greenRootPlus c lam) H x
          + greenRootMinus c lam * Real.exp (greenRootMinus c lam * x)
            * tailLo (greenRootMinus c lam) H x|
      ≤ (greenDelta c lam)⁻¹ * (B + B) :=
        mul_le_mul_of_nonneg_left htri hδ.le
    _ = 2 * (greenDelta c lam)⁻¹ * B := by ring
/-- **Deliverable 1 — uniform `C¹` bound (abstract source form).**
For the step solution `W = greenConv c λ R_W` (the committed convolution form of
`crossImplicitMap`), with the cross-source sup-bounded `|R_W| ≤ B` and the two
weighted tails integrable, the derivative is bounded UNIFORMLY by `(2/δ)·B`.

The `(2/δ)` is the committed kernel-derivative `L¹` norm `‖Kλ'‖₁`; the bound is
uniform in `k` (each step) and in `u` (the frozen profile), depending only on the
sup-bound `B` and `λ`. -/
theorem crossImplicitStep_deriv_bound (hlam : 0 < lam) {R_W : ℝ → ℝ} {B : ℝ}
    (hcont : Continuous R_W) (hB : ∀ y, |R_W y| ≤ B)
    (hHi : ∀ x, IntegrableOn (gWeight (greenRootPlus c lam) R_W) (Ioi x))
    (hLo : ∀ x, IntegrableOn (gWeight (greenRootMinus c lam) R_W) (Iic x))
    (x : ℝ) :
    |deriv (greenConv c lam R_W) x| ≤ 2 * (greenDelta c lam)⁻¹ * B := by
  rw [(greenConv_hasDerivAt hcont hHi hLo x).deriv]
  exact greenConvDeriv_abs_le hlam hB hHi hLo x
/-- **Deliverable 4 — continuity of the locally-uniform limit.**
If `z k` are all continuous and `z → f` locally uniformly, then `f` is
continuous.  This discharges the carried `hcont` of `rotheLimit_mem_trap`. -/
theorem continuous_of_locallyUniform {z : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hcont : ∀ k, Continuous (z k))
    (hLU : LocallyUniformConverges z f) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  set R : ℝ := |x₀| + 1 with hR_def
  have hR : 0 < R := by rw [hR_def]; positivity
  have hx₀R : x₀ ∈ Set.Icc (-R) R := by
    have : |x₀| ≤ R := by rw [hR_def]; linarith
    exact abs_le.mp this
  -- pick k with sup error < ε/3 on [−R,R]
  obtain ⟨k, hk⟩ := (hLU R hR (ε/3) (by linarith)).exists
  -- z k continuous at x₀: get δ s.t. dist x x₀ < δ → and x ∈ [−R,R]
  have hzk_cont := (hcont k).continuousAt (x := x₀)
  rw [Metric.continuousAt_iff] at hzk_cont
  obtain ⟨δ₁, hδ₁, hzkδ⟩ := hzk_cont (ε/3) (by linarith)
  -- also keep x within [−R,R]: dist x x₀ < 1 ⟹ |x| ≤ |x₀|+1 = R
  refine ⟨min δ₁ 1, by positivity, fun x hx => ?_⟩
  have hx_lt_δ₁ : dist x x₀ < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_lt_1 : dist x x₀ < 1 := lt_of_lt_of_le hx (min_le_right _ _)
  have hxR : x ∈ Set.Icc (-R) R := by
    rw [Real.dist_eq] at hx_lt_1
    have : |x| ≤ R := by
      have := abs_sub_abs_le_abs_sub x x₀
      rw [hR_def]; nlinarith [abs_nonneg (x - x₀), le_of_lt hx_lt_1]
    exact abs_le.mp this
  -- triangle: dist (f x) (f x₀) ≤ |f x − z k x| + |z k x − z k x₀| + |z k x₀ − f x₀|
  have e1 : |f x - z k x| < ε/3 := by
    rw [abs_sub_comm]; exact hk x hxR
  have e2 : |z k x - z k x₀| < ε/3 := by
    rw [← Real.dist_eq]; exact hzkδ hx_lt_δ₁
  have e3 : |z k x₀ - f x₀| < ε/3 := hk x₀ hx₀R
  rw [Real.dist_eq]
  have e : f x - f x₀ = (f x - z k x) + (z k x - z k x₀) + (z k x₀ - f x₀) := by ring
  rw [e]
  have htri : |(f x - z k x) + (z k x - z k x₀) + (z k x₀ - f x₀)|
      ≤ |f x - z k x| + |z k x - z k x₀| + |z k x₀ - f x₀| := by
    calc |(f x - z k x) + (z k x - z k x₀) + (z k x₀ - f x₀)|
        ≤ |(f x - z k x) + (z k x - z k x₀)| + |z k x₀ - f x₀| := abs_add_le _ _
      _ ≤ |f x - z k x| + |z k x - z k x₀| + |z k x₀ - f x₀| := by
          have := abs_add_le (f x - z k x) (z k x - z k x₀); linarith
  linarith [htri, e1, e2, e3]
end Chemotaxis.Paper1
end
end


