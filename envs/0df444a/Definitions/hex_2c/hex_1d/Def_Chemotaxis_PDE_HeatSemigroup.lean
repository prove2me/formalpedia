-- Prove2me | Definitions.hex_2c.hex_1d.Def_Chemotaxis_PDE_HeatSemigroup
-- name    : Chemotaxis_PDE_HeatSemigroup
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:25.690398+00:00
-- url     : https://prove2.me/theorems/2c1d15d6-f21e-529a-8b53-222eb618e152
-- title:
--   Whole-line heat semigroups and Neumann spectral estimates
-- statement:
--   This collection defines Gaussian heat flow and its exponentially damped version for real-valued functions on $\mathbb R$. At positive time these are
--   $$
--    G_t(x)=\frac{e^{-x^2/(4t)}}{\sqrt{4\pi t}},\qquad (H_tf)(x)=\int_{\mathbb R}G_t(x-y)f(y)\,dy,\qquad (\widetilde H_tf)(x)=e^{-t}(H_tf)(x).
--   $$
--   At positive time the kernel is integrable, strictly positive, and bounded above by $(4\pi t)^{-1/2}$. Its integral and absolute integral are both one, and $y\mapsto G_t(x-y)$ has integral one for every real $x$. Evenness and $G_t(x-y)=G_t(y-x)$ are stated without a positivity restriction on time. For $t>0$, the derivative is $G_t'(x)=-xG_t(x)/(2t)$, and differentiation in $x$ of $G_t(x-y)$ gives the same formula with $x-y$ in place of $x$. The pointwise absolute derivative bound is $(2t)^{-1}(4\pi t)^{-1/2}(\sqrt{1/(4t)})^{-1}$. The derivative and its absolute value are integrable, the absolute value is even, and its integral is $2/\sqrt{4\pi t}$. Damping multiplies this last integral by $e^{-t}$. The auxiliary Gaussian moment integrals of $xe^{-bx^2}$ on $(0,\infty)$ and $|x|e^{-bx^2}$ on $\mathbb R$ are $1/(2b)$ and $1/b$, respectively, for $b>0$. Further auxiliary facts concern translated kernels, integrability and absolute convolution bounds for bounded data, and order preservation, positivity, constant data, and uniform bounds for the heat operators. The interval part introduces the homogeneous Neumann modes $\cos(n\pi x)$, their eigenvalues $(n\pi)^2$, the heat and gradient multipliers, coefficient energies and their square-root norms, and pointwise heat weights and series. Auxiliary estimates control the gradient energy by the input energy and bound the pointwise heat weights by trace terms. The nonzero reciprocal spectrum provides a majorant for the heat trace, and an infinite-series Cauchy–Schwarz bound relates the pointwise series to the coefficient norm. The associated $L^2$ gradient and $L^2\to L^\infty$ heat constants are introduced separately from these estimates.
--
--   The whole-line results quantify how Gaussian convolution and its damped version act on bounded data, including the effect of one spatial derivative. The interval results express gradient and pointwise smoothing bounds in terms of Neumann spectral energies and traces.
-- source:
--   Chemotaxis/PDE/HeatSemigroup.lean, lines 30-2026, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real
noncomputable section
/-- The heat kernel on ℝ at time t > 0. -/
def heatKernel (t : ℝ) (x : ℝ) : ℝ :=
  1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-x ^ 2 / (4 * t))
/-- The heat semigroup acting on a function f. -/
def heatSemigroup (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, heatKernel t (x - y) * f y
/-- The modified semigroup e^{(Δ-I)t} = e^{-t} e^{tΔ} used in the paper. -/
def modifiedSemigroup (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-t) * heatSemigroup t f x
/-- The heat kernel is nonneg for t > 0. -/
lemma heatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 ≤ heatKernel t x := by
  unfold heatKernel
  have hcoeff : 0 ≤ 1 / Real.sqrt (4 * Real.pi * t) := by positivity
  exact mul_nonneg hcoeff (Real.exp_nonneg _)
/-- The heat kernel is strictly positive for positive time. -/
lemma heatKernel_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < heatKernel t x := by
  unfold heatKernel
  have hden : 0 < Real.sqrt (4 * Real.pi * t) := by
    exact Real.sqrt_pos.2 (by positivity)
  exact mul_pos (div_pos zero_lt_one hden) (Real.exp_pos _)
/-- The heat kernel pointwise bound: `G(t,x) ≤ 1 / sqrt(4πt)`. -/
theorem heatKernel_pointwise_bound {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x ≤ 1 / Real.sqrt (4 * Real.pi * t) := by
  unfold heatKernel
  exact mul_le_of_le_one_right
    (div_nonneg one_pos.le (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg x)) (by linarith)))
/-- The heat kernel integrates to 1: ∫ G(t,x) dx = 1 for t > 0.
    This is the Gaussian integral. -/
theorem heatKernel_integral_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, heatKernel t x = 1 := by
  unfold heatKernel
  rw [show (fun x : ℝ => 1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-x ^ 2 / (4 * t))) =
    (fun x => 1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(1/(4*t)) * x ^ 2)) from by
      ext x; congr 1; ring_nf]
  rw [MeasureTheory.integral_const_mul, integral_gaussian (1/(4*t))]
  have h4pt : 0 < 4 * Real.pi * t := by positivity
  have hsqrt_ne : Real.sqrt (4 * Real.pi * t) ≠ 0 := Real.sqrt_ne_zero'.mpr h4pt
  field_simp [hsqrt_ne]
theorem heatKernel_integral_abs_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, |heatKernel t x| = 1 := by
  rw [show (fun x : ℝ => |heatKernel t x|) =
      (fun x : ℝ => heatKernel t x) from by
        ext x
        exact abs_of_nonneg (heatKernel_nonneg ht x)]
  exact heatKernel_integral_eq_one ht
/-- The heat kernel is even: G(t, -x) = G(t, x). -/
lemma heatKernel_neg (t x : ℝ) : heatKernel t (-x) = heatKernel t x := by
  unfold heatKernel; congr 1; congr 1; ring
/-- The heat kernel is symmetric: G(t, x-y) = G(t, y-x). -/
lemma heatKernel_sub_comm (t x y : ℝ) :
    heatKernel t (x - y) = heatKernel t (y - x) := by
  rw [show y - x = -(x - y) from by ring, heatKernel_neg]
/-- The heat kernel integrates to 1 after translation: ∫ G(t, x-y) dy = 1. -/
theorem heatKernel_integral_translated {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, heatKernel t (x - y) = 1 := by
  have key : (fun y : ℝ => heatKernel t (x - y)) =
      (fun y => (fun z => heatKernel t z) (y + (-x))) := by
    ext y; simp only; rw [show x - y = -(y + (-x)) from by ring, heatKernel_neg]
  rw [key, integral_add_right_eq_self, heatKernel_integral_eq_one ht]
/-- The heat kernel is integrable. -/
lemma heatKernel_integrable {t : ℝ} (ht : 0 < t) :
    MeasureTheory.Integrable (fun x => heatKernel t x) := by
  unfold heatKernel
  have hb : 0 < 1 / (4 * t) := by positivity
  rw [show (fun x : ℝ => 1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-x ^ 2 / (4 * t))) =
    (fun x => 1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(1/(4*t)) * x ^ 2)) from by
      ext x; congr 1; ring_nf]
  exact (integrable_exp_neg_mul_sq hb).const_mul _
lemma heatKernel_hasDerivAt {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z : ℝ => heatKernel t z)
      (-(x / (2 * t)) * heatKernel t x) x := by
  have hden : 4 * t ≠ 0 := by nlinarith [ht]
  have harg :
      HasDerivAt (fun z : ℝ => -z ^ 2 / (4 * t))
        (-(x / (2 * t))) x := by
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
      have hsimpa := ((hasDerivAt_id x).mul (hasDerivAt_id x))
      first
        | exact hsimpa
        | (have hsimpa := hsimpa; simp only [id_eq, one_mul, mul_one, pow_two, two_mul] at hsimpa ⊢;
           exact hsimpa)
    have hdiv := hsq.div_const (4 * t)
    have harg0 :
        HasDerivAt (fun z : ℝ => -(z ^ 2 / (4 * t)))
          (-(2 * x / (4 * t))) x :=
      hdiv.neg
    convert harg0 using 1
    · ext z
      field_simp [hden]
    · field_simp [hden]
      ring
  unfold heatKernel
  convert harg.exp.const_mul (1 / Real.sqrt (4 * Real.pi * t)) using 1 <;> (try rfl)
  ring
lemma deriv_heatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun z : ℝ => heatKernel t z) x =
      -(x / (2 * t)) * heatKernel t x :=
  (heatKernel_hasDerivAt ht x).deriv
/-- Pointwise bound for the spatial derivative of the heat kernel. -/
theorem heatKernel_deriv_pointwise_bound {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |deriv (fun z : ℝ => heatKernel t z) x| ≤
      ((1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) *
        (Real.sqrt (1 / (4 * t)))⁻¹ := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * t) := by positivity
  have hsqrt_ne : Real.sqrt (4 * Real.pi * t) ≠ 0 := ne_of_gt hsqrt_pos
  have hcoeff_nonneg :
      0 ≤ (1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t)) := by
    positivity
  rw [deriv_heatKernel ht]
  unfold heatKernel
  have hrepr :
      -(x / (2 * t)) *
          (1 / Real.sqrt (4 * Real.pi * t) *
            Real.exp (-x ^ 2 / (4 * t))) =
        -(((1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) *
          Real.mulExpNegMulSq (1 / (4 * t)) x) := by
    unfold Real.mulExpNegMulSq
    rw [show -(1 / (4 * t) * x * x) = -x ^ 2 / (4 * t) by ring]
    field_simp [ht_ne, hsqrt_ne]
  rw [hrepr, abs_neg, abs_mul, abs_of_nonneg hcoeff_nonneg]
  exact mul_le_mul_of_nonneg_left
    (Real.abs_mulExpNegMulSq_le (by positivity : 0 < 1 / (4 * t)))
    hcoeff_nonneg
lemma heatKernel_deriv_integrable {t : ℝ} (ht : 0 < t) :
    MeasureTheory.Integrable
      (fun x : ℝ => deriv (fun z : ℝ => heatKernel t z) x) := by
  have hb : 0 < 1 / (4 * t) := by positivity
  have hbase :
      MeasureTheory.Integrable
        (fun x : ℝ => x * Real.exp (-(1 / (4 * t)) * x ^ 2)) :=
    integrable_mul_exp_neg_mul_sq hb
  convert
    hbase.const_mul (-(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t)))
    using 1
  ext x
  rw [deriv_heatKernel ht]
  unfold heatKernel
  rw [show -x ^ 2 / (4 * t) = -(1 / (4 * t)) * x ^ 2 by ring]
  ring
lemma heatKernel_deriv_abs_integrable {t : ℝ} (ht : 0 < t) :
    MeasureTheory.Integrable
      (fun x : ℝ => |deriv (fun z : ℝ => heatKernel t z) x|) := by
  simpa [Real.norm_eq_abs] using (heatKernel_deriv_integrable ht).norm
lemma integral_Ioi_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2) =
      1 / (2 * b) := by
  have h :=
    integral_rpow_mul_exp_neg_mul_rpow
      (p := 2) (q := 1) (b := b)
      (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 1) hb
  rw [show
      ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) by
        congr 1
        ext x
        rw [Real.rpow_one]
        congr 1
        rw [Real.rpow_two]]
  rw [h]
  have hpow : b ^ (-(1 + 1) / 2 : ℝ) = b⁻¹ := by
    rw [show (-(1 + 1) / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hpow, show (((1 : ℝ) + 1) / 2) = 1 by norm_num, Real.Gamma_one]
  field_simp [ne_of_gt hb]
lemma integral_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, |x| * Real.exp (-b * x ^ 2) = 1 / b := by
  have hcomp :=
    integral_comp_abs
      (f := fun x : ℝ => x * Real.exp (-b * x ^ 2))
  have hfun :
      (fun x : ℝ => |x| * Real.exp (-b * x ^ 2)) =
        fun x : ℝ => (fun z : ℝ => z * Real.exp (-b * z ^ 2)) |x| := by
    ext x
    simp [sq_abs]
  rw [hfun, hcomp, integral_Ioi_mul_exp_neg_mul_sq hb]
  field_simp [ne_of_gt hb]
theorem heatKernel_deriv_abs_integral {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, |deriv (fun z : ℝ => heatKernel t z) x| =
      2 / Real.sqrt (4 * Real.pi * t) := by
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * t) := by positivity
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hsqrt_ne : Real.sqrt (4 * Real.pi * t) ≠ 0 := ne_of_gt hsqrt_pos
  have hcoeff :
      0 < (1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t)) := by
    positivity
  have hfun :
      (fun x : ℝ => |deriv (fun z : ℝ => heatKernel t z) x|) =
        fun x : ℝ =>
          ((1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) *
            (|x| * Real.exp (-(1 / (4 * t)) * x ^ 2)) := by
    ext x
    rw [deriv_heatKernel ht]
    unfold heatKernel
    rw [show -x ^ 2 / (4 * t) = -(1 / (4 * t)) * x ^ 2 by ring]
    rw [show
        -(x / (2 * t)) *
            (1 / Real.sqrt (4 * Real.pi * t) *
              Real.exp (-(1 / (4 * t)) * x ^ 2)) =
          -((1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) *
            (x * Real.exp (-(1 / (4 * t)) * x ^ 2)) by
          field_simp [ht_ne, hsqrt_ne]
          ]
    rw [abs_mul, abs_neg, abs_of_pos hcoeff, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _)]
  rw [hfun]
  rw [MeasureTheory.integral_const_mul]
  rw [integral_abs_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t))]
  field_simp [ht_ne, hsqrt_ne]
  ring
theorem modifiedHeatKernel_deriv_abs_integral {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, |Real.exp (-t) * deriv (fun z : ℝ => heatKernel t z) x| =
      Real.exp (-t) * (2 / Real.sqrt (4 * Real.pi * t)) := by
  have hfun :
      (fun x : ℝ =>
        |Real.exp (-t) * deriv (fun z : ℝ => heatKernel t z) x|) =
        fun x : ℝ =>
          Real.exp (-t) * |deriv (fun z : ℝ => heatKernel t z) x| := by
    ext x
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  rw [hfun, MeasureTheory.integral_const_mul, heatKernel_deriv_abs_integral ht]
lemma heatKernel_deriv_abs_neg {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |deriv (fun z : ℝ => heatKernel t z) (-x)| =
      |deriv (fun z : ℝ => heatKernel t z) x| := by
  rw [deriv_heatKernel ht (-x), deriv_heatKernel ht x, heatKernel_neg]
  rw [show -((-x) / (2 * t)) * heatKernel t x =
      - (-(x / (2 * t) * heatKernel t x)) by ring]
  rw [abs_neg]
  congr 1
  ring
lemma heatKernel_translated_hasDerivAt_left {t : ℝ} (ht : 0 < t)
    (x y : ℝ) :
    HasDerivAt (fun z : ℝ => heatKernel t (z - y))
      (-((x - y) / (2 * t)) * heatKernel t (x - y)) x := by
  have hsimpa := (heatKernel_hasDerivAt ht (x - y)).comp x
      ((hasDerivAt_id x).sub (hasDerivAt_const x y))
  first
    | exact hsimpa
    | (have hsimpa := hsimpa; simp only [neg_mul, sub_zero, mul_one] at hsimpa ⊢; exact hsimpa)
lemma deriv_heatKernel_translated_left {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    deriv (fun z : ℝ => heatKernel t (z - y)) x =
      -((x - y) / (2 * t)) * heatKernel t (x - y) :=
  (heatKernel_translated_hasDerivAt_left ht x y).deriv
theorem heatKernel_deriv_abs_integral_translated {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    ∫ y : ℝ, |deriv (fun z : ℝ => heatKernel t (z - y)) x| =
      2 / Real.sqrt (4 * Real.pi * t) := by
  have hleft :
      (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t (z - y)) x|) =
        fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (x - y)| := by
    ext y
    rw [deriv_heatKernel_translated_left ht x y, deriv_heatKernel ht (x - y)]
  rw [hleft]
  have hshift :
      (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (x - y)|) =
        fun y : ℝ =>
          (fun w : ℝ => |deriv (fun z : ℝ => heatKernel t z) w|)
            (-(y + (-x))) := by
    ext y
    congr 1
    ring_nf
  rw [hshift]
  rw [show
      (fun y : ℝ =>
          (fun w : ℝ => |deriv (fun z : ℝ => heatKernel t z) w|)
            (-(y + (-x)))) =
        (fun y : ℝ =>
          (fun w : ℝ => |deriv (fun z : ℝ => heatKernel t z) (-w)|)
            (y + (-x))) by
        rfl]
  simp_rw [heatKernel_deriv_abs_neg ht]
  rw [show
      (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (y + -x)|) =
        (fun y : ℝ =>
          (fun w : ℝ => |deriv (fun z : ℝ => heatKernel t z) w|)
            (y + (-x))) by
        rfl]
  rw [integral_add_right_eq_self
    (fun w : ℝ => |deriv (fun z : ℝ => heatKernel t z) w|) (-x)]
  exact heatKernel_deriv_abs_integral ht
lemma heatKernel_deriv_abs_translated_integrable {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    MeasureTheory.Integrable
      (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t (z - y)) x|) := by
  have hshift :
      MeasureTheory.Integrable
        (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (x - y)|) := by
    simpa [sub_eq_add_neg, add_comm] using
      ((heatKernel_deriv_abs_integrable ht).comp_neg.comp_add_right (-x))
  convert hshift using 1
  ext y
  rw [deriv_heatKernel_translated_left ht x y, deriv_heatKernel ht (x - y)]
lemma heatKernel_deriv_translated_integrable {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    MeasureTheory.Integrable
      (fun y : ℝ => deriv (fun z : ℝ => heatKernel t (z - y)) x) := by
  have hshift :
      MeasureTheory.Integrable
        (fun y : ℝ => deriv (fun z : ℝ => heatKernel t z) (x - y)) := by
    simpa [sub_eq_add_neg, add_comm] using
      ((heatKernel_deriv_integrable ht).comp_neg.comp_add_right (-x))
  convert hshift using 1
  ext y
  rw [deriv_heatKernel_translated_left ht x y, deriv_heatKernel ht (x - y)]
lemma heatKernel_deriv_mul_bounded_integrable {t M : ℝ}
    (ht : 0 < t) {f : ℝ → ℝ} (x : ℝ)
    (hf : ∀ y, |f y| ≤ M)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume) :
    MeasureTheory.Integrable
      (fun y : ℝ => deriv (fun z : ℝ => heatKernel t (z - y)) x * f y) :=
  (heatKernel_deriv_translated_integrable ht x).mul_bdd hf_meas
    (Filter.Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using hf y)
theorem heatKernel_deriv_mul_bounded_integral_abs_le {t M : ℝ}
    (ht : 0 < t) (_hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf : ∀ y, |f y| ≤ M) (x : ℝ) :
    ∫ y : ℝ, |deriv (fun z : ℝ => heatKernel t (z - y)) x * f y| ≤
      (2 / Real.sqrt (4 * Real.pi * t)) * M := by
  have hmajor_int :
      MeasureTheory.Integrable
        (fun y : ℝ =>
          |deriv (fun z : ℝ => heatKernel t (z - y)) x| * M) :=
    (heatKernel_deriv_abs_translated_integrable ht x).mul_const M
  calc
    ∫ y : ℝ, |deriv (fun z : ℝ => heatKernel t (z - y)) x * f y|
        ≤ ∫ y : ℝ,
            |deriv (fun z : ℝ => heatKernel t (z - y)) x| * M := by
          apply MeasureTheory.integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall fun y => abs_nonneg _
          · exact hmajor_int
          · exact Filter.Eventually.of_forall fun y => by
              simpa [abs_mul] using
                mul_le_mul_of_nonneg_left (hf y)
                  (abs_nonneg
                    (deriv (fun z : ℝ => heatKernel t (z - y)) x))
    _ = (2 / Real.sqrt (4 * Real.pi * t)) * M := by
          rw [MeasureTheory.integral_mul_const,
            heatKernel_deriv_abs_integral_translated ht x]
theorem modifiedHeatKernel_deriv_mul_bounded_integral_abs_le {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf : ∀ y, |f y| ≤ M) (x : ℝ) :
    ∫ y : ℝ,
        |Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y)) x * f y)| ≤
      Real.exp (-t) * ((2 / Real.sqrt (4 * Real.pi * t)) * M) := by
  have hfun :
      (fun y : ℝ =>
        |Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y)) x * f y)|) =
        fun y : ℝ =>
          Real.exp (-t) *
            |deriv (fun z : ℝ => heatKernel t (z - y)) x * f y| := by
    ext y
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  rw [hfun, MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (heatKernel_deriv_mul_bounded_integral_abs_le ht hM hf x)
    (Real.exp_nonneg _)
theorem modifiedHeatKernel_deriv_convolution_bounded_abs_le {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf : ∀ y, |f y| ≤ M) (x : ℝ) :
    |∫ y : ℝ,
        Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y)) x * f y)| ≤
      Real.exp (-t) * ((2 / Real.sqrt (4 * Real.pi * t)) * M) := by
  calc
    |∫ y : ℝ,
        Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y)) x * f y)|
        ≤ ∫ y : ℝ,
            ‖Real.exp (-t) *
              (deriv (fun z : ℝ => heatKernel t (z - y)) x * f y)‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
    _ = ∫ y : ℝ,
            |Real.exp (-t) *
              (deriv (fun z : ℝ => heatKernel t (z - y)) x * f y)| := by
          simp [Real.norm_eq_abs]
    _ ≤ Real.exp (-t) * ((2 / Real.sqrt (4 * Real.pi * t)) * M) :=
          modifiedHeatKernel_deriv_mul_bounded_integral_abs_le ht hM hf x
/-- The translated heat kernel is integrable. -/
lemma heatKernel_translated_integrable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MeasureTheory.Integrable (fun y => heatKernel t (x - y)) := by
  have h := heatKernel_integrable ht
  have key : (fun y : ℝ => heatKernel t (x - y)) =
      (fun y => (fun z => heatKernel t z) (-(y + (-x)))) := by
    ext y; congr 1; ring
  rw [key, show (fun y : ℝ => (fun z => heatKernel t z) (-(y + -x))) =
    (fun y => (fun z => heatKernel t (-z)) (y + (-x))) from rfl]
  simp_rw [heatKernel_neg]
  rw [show (fun y : ℝ => heatKernel t (y + -x)) =
    (fun y => (fun z => heatKernel t z) (y + (-x))) from rfl]
  exact h.comp_add_right (-x)
/-- The heat kernel (translated) times a bounded function is integrable. -/
lemma heatKernel_mul_bounded_integrable {t : ℝ} (ht : 0 < t) (x : ℝ)
    {f : ℝ → ℝ} {M : ℝ} (hf : ∀ y, |f y| ≤ M)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume) :
    MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y) :=
  (heatKernel_translated_integrable ht x).mul_bdd hf_meas
    (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hf y)
/-- The comparison principle for the heat equation:
    If f ≤ g pointwise, then e^{tΔ} f ≤ e^{tΔ} g. -/
theorem heatSemigroup_mono {x₀ : ℝ} {f g : ℝ → ℝ} (hfg : ∀ x, f x ≤ g x)
    {t : ℝ} (ht : 0 < t)
    (hf_int : MeasureTheory.Integrable (fun y => heatKernel t (x₀ - y) * f y))
    (hg_int : MeasureTheory.Integrable (fun y => heatKernel t (x₀ - y) * g y)) :
    heatSemigroup t f x₀ ≤ heatSemigroup t g x₀ := by
  unfold heatSemigroup
  exact MeasureTheory.integral_mono hf_int hg_int
    (fun y => mul_le_mul_of_nonneg_left (hfg y) (heatKernel_nonneg ht _))
theorem heatSemigroup_nonneg {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    ∀ x, 0 ≤ heatSemigroup t f x := by
  intro x
  unfold heatSemigroup
  exact MeasureTheory.integral_nonneg
    (fun y => mul_nonneg (heatKernel_nonneg ht _) (hf_nn y))
/-- L^∞ bound: ‖e^{(Δ-I)t} f‖_∞ ≤ e^{-t} ‖f‖_∞. -/
theorem heatSemigroup_abs_bound {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) {t : ℝ} (ht : 0 < t) (_hM : 0 ≤ M)
    (_hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume) :
    ∀ x, |heatSemigroup t f x| ≤ M := by
  intro x; unfold heatSemigroup
  calc |∫ y, heatKernel t (x - y) * f y|
      ≤ ∫ y, ‖heatKernel t (x - y) * f y‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ = ∫ y, heatKernel t (x - y) * |f y| := by
        congr 1; ext y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg ht _)]
    _ ≤ ∫ y, heatKernel t (x - y) * M := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun y =>
            mul_nonneg (heatKernel_nonneg ht _) (abs_nonneg _))
        · exact (heatKernel_translated_integrable ht x).mul_const M
        · exact Filter.Eventually.of_forall (fun y =>
            mul_le_mul_of_nonneg_left (hf y) (heatKernel_nonneg ht _))
    _ = M := by
        rw [show (fun y => heatKernel t (x - y) * M) = (fun y => M * heatKernel t (x - y)) from by
          ext y; ring]
        rw [MeasureTheory.integral_const_mul, heatKernel_integral_translated ht x, mul_one]
theorem modifiedSemigroup_Linfty_bound {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) {t : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume) :
    ∀ x, |modifiedSemigroup t f x| ≤ Real.exp (-t) * M := by
  intro x; unfold modifiedSemigroup
  rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left (heatSemigroup_abs_bound hf ht hM hf_meas x) (Real.exp_nonneg _)
theorem heatSemigroup_const {c : ℝ} {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatSemigroup t (fun _ => c) x = c := by
  unfold heatSemigroup
  rw [show (fun y => heatKernel t (x - y) * c) =
      (fun y => c * heatKernel t (x - y)) from by ext y; ring]
  rw [MeasureTheory.integral_const_mul, heatKernel_integral_translated ht x, mul_one]
theorem heatSemigroup_upper_bound_of_bound {f : ℝ → ℝ} {M Mf : ℝ}
    (hf_le : ∀ x, f x ≤ M) (hf_bound : ∀ x, |f x| ≤ Mf)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    {t : ℝ} (ht : 0 < t) :
    ∀ x, heatSemigroup t f x ≤ M := by
  intro x
  have hf_int :
      MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y) :=
    heatKernel_mul_bounded_integrable ht x hf_bound hf_meas
  have hconst_int :
      MeasureTheory.Integrable (fun y => heatKernel t (x - y) * M) :=
    (heatKernel_translated_integrable ht x).mul_const M
  have hmono :
      heatSemigroup t f x ≤ heatSemigroup t (fun _ : ℝ => M) x :=
    heatSemigroup_mono (f := f) (g := fun _ : ℝ => M)
      hf_le ht hf_int hconst_int
  simpa [heatSemigroup_const ht x] using hmono
theorem modifiedSemigroup_nonneg {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    ∀ x, 0 ≤ modifiedSemigroup t f x := by
  intro x; unfold modifiedSemigroup
  exact mul_nonneg (Real.exp_nonneg _) (heatSemigroup_nonneg hf_nn ht x)
theorem modifiedSemigroup_upper_bound {f : ℝ → ℝ} {M Mf t : ℝ}
    (hf_le : ∀ x, f x ≤ M) (hf_bound : ∀ x, |f x| ≤ Mf)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (ht : 0 < t) :
    ∀ x, modifiedSemigroup t f x ≤ Real.exp (-t) * M := by
  intro x
  unfold modifiedSemigroup
  exact mul_le_mul_of_nonneg_left
    (heatSemigroup_upper_bound_of_bound hf_le hf_bound hf_meas ht x)
    (Real.exp_nonneg _)
lemma heatKernel_zero (x : ℝ) : heatKernel 0 x = 0 := by
  unfold heatKernel
  simp [mul_zero, Real.sqrt_zero, div_zero]
lemma heatSemigroup_zero (f : ℝ → ℝ) (x : ℝ) : heatSemigroup 0 f x = 0 := by
  unfold heatSemigroup
  simp [heatKernel_zero, zero_mul]
theorem heatSemigroup_neg (f : ℝ → ℝ) (t x : ℝ) :
    heatSemigroup t (fun y => -f y) x = -heatSemigroup t f x := by
  simpa [heatSemigroup] using
    (MeasureTheory.integral_neg (fun y => heatKernel t (x - y) * f y))
theorem modifiedSemigroup_neg (f : ℝ → ℝ) (t x : ℝ) :
    modifiedSemigroup t (fun y => -f y) x = -modifiedSemigroup t f x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_neg]
  ring
theorem heatSemigroup_const_mul (a : ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    heatSemigroup t (fun y => a * f y) x = a * heatSemigroup t f x := by
  unfold heatSemigroup
  rw [show (fun y => heatKernel t (x - y) * (a * f y)) =
      (fun y => a * (heatKernel t (x - y) * f y)) from by
        ext y
        ring]
  exact MeasureTheory.integral_const_mul _ _
/-- Neumann cosine eigenvalues on the unit interval, `λ_n = (nπ)^2`. -/
def unitIntervalCosineEigenvalue (n : ℕ) : ℝ :=
  ((n : ℝ) * Real.pi) ^ 2
/-- Spectral multiplier for the squared `L²` norm of the gradient after heat flow. -/
def unitIntervalCosineHeatGradientMultiplier (t : ℝ) (n : ℕ) : ℝ :=
  unitIntervalCosineEigenvalue n *
    Real.exp (-2 * t * unitIntervalCosineEigenvalue n)
/-- The explicit interval cosine heat-gradient `L²` smoothing constant. -/
def unitIntervalCosineHeatGradientL2Constant (t : ℝ) : ℝ :=
  Real.sqrt (1 / (2 * t))
/-- Elementary exponential bound used for the spectral heat multiplier. -/
lemma real_mul_exp_neg_le_one {x : ℝ} (_hx : 0 ≤ x) :
    x * Real.exp (-x) ≤ 1 := by
  have hx_le_exp : x ≤ Real.exp x := by
    calc
      x ≤ x + 1 := by linarith
      _ ≤ Real.exp x := Real.add_one_le_exp x
  calc
    x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) := by
      exact mul_le_mul_of_nonneg_right hx_le_exp (Real.exp_nonneg _)
    _ = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
/-- Pointwise spectral multiplier bound for the interval cosine heat flow. -/
lemma unitIntervalCosineHeatGradientMultiplier_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    unitIntervalCosineHeatGradientMultiplier t n ≤ 1 / (2 * t) := by
  let lambda := unitIntervalCosineEigenvalue n
  have hlambda : 0 ≤ lambda := by
    dsimp [lambda, unitIntervalCosineEigenvalue]
    positivity
  have ht2 : 0 < 2 * t := by positivity
  have hx : 0 ≤ 2 * t * lambda := by positivity
  have hbasic :
      (2 * t * lambda) * Real.exp (-(2 * t * lambda)) ≤ 1 :=
    real_mul_exp_neg_le_one hx
  have hscaled :
      (1 / (2 * t)) * ((2 * t * lambda) * Real.exp (-(2 * t * lambda))) ≤
        (1 / (2 * t)) * 1 := by
    exact mul_le_mul_of_nonneg_left hbasic (by positivity)
  calc
    unitIntervalCosineHeatGradientMultiplier t n
        = (1 / (2 * t)) *
            ((2 * t * lambda) * Real.exp (-(2 * t * lambda))) := by
          dsimp [unitIntervalCosineHeatGradientMultiplier, lambda]
          field_simp [ne_of_gt ht2]
    _ ≤ (1 / (2 * t)) * 1 := hscaled
    _ = 1 / (2 * t) := by ring
/-- Finite cosine-coefficient `L²` energy on the unit interval. -/
def unitIntervalCosineL2Energy (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ n ∈ s, (a n) ^ 2
/-- Finite cosine-coefficient gradient energy after heat flow on the unit interval. -/
def unitIntervalCosineHeatGradientEnergy
    (t : ℝ) (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ n ∈ s, unitIntervalCosineHeatGradientMultiplier t n * (a n) ^ 2
/-- Finite cosine-coefficient `L²` norm on the unit interval. -/
def unitIntervalCosineL2Norm (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  Real.sqrt (unitIntervalCosineL2Energy s a)
/-- Finite cosine-coefficient gradient `L²` norm after heat flow. -/
def unitIntervalCosineHeatGradientL2Norm
    (t : ℝ) (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  Real.sqrt (unitIntervalCosineHeatGradientEnergy t s a)
/-- Infinite cosine-coefficient `L²` energy on the unit interval. -/
def unitIntervalCosineL2TsumEnergy (a : ℕ → ℝ) : ℝ :=
  ∑' n, (a n) ^ 2
/-- Infinite cosine-coefficient gradient energy after heat flow on the unit interval. -/
def unitIntervalCosineHeatGradientTsumEnergy (t : ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑' n, unitIntervalCosineHeatGradientMultiplier t n * (a n) ^ 2
/-- `tsum` cosine-coefficient `L²` gradient smoothing on the unit interval. -/
lemma unitIntervalCosineHeatGradientTsumEnergy_le {t : ℝ} (ht : 0 < t)
    {a : ℕ → ℝ} (ha : Summable fun n => (a n) ^ 2) :
    unitIntervalCosineHeatGradientTsumEnergy t a ≤
      (1 / (2 * t)) * unitIntervalCosineL2TsumEnergy a := by
  have hnonneg :
      ∀ n, 0 ≤ unitIntervalCosineHeatGradientMultiplier t n * (a n) ^ 2 := by
    intro n
    exact mul_nonneg (by
      dsimp [unitIntervalCosineHeatGradientMultiplier,
        unitIntervalCosineEigenvalue]
      positivity) (sq_nonneg (a n))
  have hdom :
      ∀ n, unitIntervalCosineHeatGradientMultiplier t n * (a n) ^ 2 ≤
        (1 / (2 * t)) * (a n) ^ 2 := by
    intro n
    exact mul_le_mul_of_nonneg_right
      (unitIntervalCosineHeatGradientMultiplier_le ht n) (sq_nonneg (a n))
  have hweighted :
      Summable fun n => unitIntervalCosineHeatGradientMultiplier t n * (a n) ^ 2 :=
    Summable.of_nonneg_of_le hnonneg hdom (ha.mul_left (1 / (2 * t)))
  calc
    unitIntervalCosineHeatGradientTsumEnergy t a
        = ∑' n, unitIntervalCosineHeatGradientMultiplier t n * (a n) ^ 2 := rfl
    _ ≤ ∑' n, (1 / (2 * t)) * (a n) ^ 2 :=
        hweighted.tsum_le_tsum hdom (ha.mul_left (1 / (2 * t)))
    _ = (1 / (2 * t)) * ∑' n, (a n) ^ 2 :=
        Summable.tsum_mul_left (1 / (2 * t)) ha
    _ = (1 / (2 * t)) * unitIntervalCosineL2TsumEnergy a := rfl
/-- Infinite cosine-coefficient `L²` norm on the unit interval. -/
def unitIntervalCosineL2TsumNorm (a : ℕ → ℝ) : ℝ :=
  Real.sqrt (unitIntervalCosineL2TsumEnergy a)
/-- Infinite cosine-coefficient gradient `L²` norm after heat flow. -/
def unitIntervalCosineHeatGradientTsumL2Norm (t : ℝ) (a : ℕ → ℝ) : ℝ :=
  Real.sqrt (unitIntervalCosineHeatGradientTsumEnergy t a)
/-- Neumann cosine mode on the unit interval. -/
def unitIntervalCosineMode (n : ℕ) (x : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * Real.pi * x)
/-- Pointwise coefficient multiplying the `n`-th cosine coefficient after heat flow. -/
def unitIntervalCosineHeatPointWeight (t x : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-t * unitIntervalCosineEigenvalue n) *
    unitIntervalCosineMode n x
/-- Cosine-coefficient model for the interval heat semigroup value at `x`. -/
def unitIntervalCosineHeatValue (t : ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, unitIntervalCosineHeatPointWeight t x n * a n
/-- Pointwise heat trace controlling evaluation at `x`. -/
def unitIntervalCosineHeatPointEnergy (t x : ℝ) : ℝ :=
  ∑' n, (unitIntervalCosineHeatPointWeight t x n) ^ 2
/-- The cosine heat trace without the pointwise cosine factor. -/
def unitIntervalCosineHeatTrace (t : ℝ) : ℝ :=
  ∑' n, Real.exp (-2 * t * unitIntervalCosineEigenvalue n)
/-- The squared point-evaluation weight is bounded by the heat-trace summand. -/
lemma unitIntervalCosineHeatPointWeight_sq_le_traceTerm (t x : ℝ) (n : ℕ) :
    (unitIntervalCosineHeatPointWeight t x n) ^ 2 ≤
      Real.exp (-2 * t * unitIntervalCosineEigenvalue n) := by
  have hcos : (unitIntervalCosineMode n x) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    exact abs_cos_le_one _
  have hexp_sq_nonneg :
      0 ≤ (Real.exp (-t * unitIntervalCosineEigenvalue n)) ^ 2 :=
    sq_nonneg _
  calc
    (unitIntervalCosineHeatPointWeight t x n) ^ 2
        = (Real.exp (-t * unitIntervalCosineEigenvalue n)) ^ 2 *
            (unitIntervalCosineMode n x) ^ 2 := by
          dsimp [unitIntervalCosineHeatPointWeight]
          ring
    _ ≤ (Real.exp (-t * unitIntervalCosineEigenvalue n)) ^ 2 * 1 := by
          exact mul_le_mul_of_nonneg_left hcos hexp_sq_nonneg
    _ = Real.exp (-2 * t * unitIntervalCosineEigenvalue n) := by
          rw [mul_one, sq, ← Real.exp_add]
          congr 1
          ring
/-- Cauchy-Schwarz for real `tsum`s, in square-root `L²` form. -/
lemma real_abs_tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq
    {u v : ℕ → ℝ} (hu : Summable fun n => (u n) ^ 2)
    (hv : Summable fun n => (v n) ^ 2) :
    |∑' n, u n * v n| ≤
      Real.sqrt (∑' n, (u n) ^ 2) *
        Real.sqrt (∑' n, (v n) ^ 2) := by
  have hprod :
      Summable fun n => |u n * v n| := by
    have hdom :
        ∀ n, |u n * v n| ≤
          (1 / 2) * (u n) ^ 2 + (1 / 2) * (v n) ^ 2 := by
      intro n
      rw [abs_mul]
      have hsq := sq_nonneg (|u n| - |v n|)
      nlinarith [sq_abs (u n), sq_abs (v n), hsq]
    exact Summable.of_nonneg_of_le (fun n => abs_nonneg _)
      hdom ((hu.mul_left (1 / 2)).add (hv.mul_left (1 / 2)))
  have hprod_norm :
      Summable fun n => ‖u n * v n‖ := by
    simpa [Real.norm_eq_abs] using hprod
  have habs_tsum :
      (∑' n, |u n * v n|) ≤
        Real.sqrt (∑' n, (u n) ^ 2) *
          Real.sqrt (∑' n, (v n) ^ 2) := by
    apply Real.tsum_le_of_sum_le (fun n => abs_nonneg _)
    intro s
    have hu_sum :
        ∑ n ∈ s, (u n) ^ 2 ≤ ∑' n, (u n) ^ 2 :=
      hu.sum_le_tsum s (fun n _hn => sq_nonneg (u n))
    have hv_sum :
        ∑ n ∈ s, (v n) ^ 2 ≤ ∑' n, (v n) ^ 2 :=
      hv.sum_le_tsum s (fun n _hn => sq_nonneg (v n))
    calc
      ∑ n ∈ s, |u n * v n|
          = ∑ n ∈ s, |u n| * |v n| := by
            apply Finset.sum_congr rfl
            intro n _hn
            rw [abs_mul]
      _ ≤ Real.sqrt (∑ n ∈ s, |u n| ^ 2) *
            Real.sqrt (∑ n ∈ s, |v n| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s (fun n => |u n|) (fun n => |v n|)
      _ = Real.sqrt (∑ n ∈ s, (u n) ^ 2) *
            Real.sqrt (∑ n ∈ s, (v n) ^ 2) := by
          simp [sq_abs]
      _ ≤ Real.sqrt (∑' n, (u n) ^ 2) *
            Real.sqrt (∑' n, (v n) ^ 2) := by
          exact mul_le_mul (Real.sqrt_le_sqrt hu_sum)
            (Real.sqrt_le_sqrt hv_sum) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
  calc
    |∑' n, u n * v n| = ‖∑' n, u n * v n‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ ∑' n, ‖u n * v n‖ := norm_tsum_le_tsum_norm hprod_norm
    _ = ∑' n, |u n * v n| := by simp [Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑' n, (u n) ^ 2) *
          Real.sqrt (∑' n, (v n) ^ 2) := habs_tsum
/-- Nonzero heat-trace summands are controlled by reciprocal eigenvalues. -/
lemma unitIntervalCosineHeatTraceTerm_le_recipEigen {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : n ≠ 0) :
    Real.exp (-2 * t * unitIntervalCosineEigenvalue n) ≤
      (1 / (2 * t)) * (1 / unitIntervalCosineEigenvalue n) := by
  let lambda := unitIntervalCosineEigenvalue n
  have hnpos_real : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hlambda_pos : 0 < lambda := by
    dsimp [lambda, unitIntervalCosineEigenvalue]
    exact sq_pos_of_pos (mul_pos hnpos_real Real.pi_pos)
  have hmult :
      lambda * Real.exp (-2 * t * lambda) ≤ 1 / (2 * t) := by
    simpa [unitIntervalCosineHeatGradientMultiplier, lambda]
      using unitIntervalCosineHeatGradientMultiplier_le ht n
  calc
    Real.exp (-2 * t * unitIntervalCosineEigenvalue n)
        = (1 / lambda) * (lambda * Real.exp (-2 * t * lambda)) := by
          change Real.exp (-2 * t * lambda) =
            (1 / lambda) * (lambda * Real.exp (-2 * t * lambda))
          field_simp [ne_of_gt hlambda_pos]
    _ ≤ (1 / lambda) * (1 / (2 * t)) := by
          exact mul_le_mul_of_nonneg_left hmult (by positivity)
    _ = (1 / (2 * t)) * (1 / unitIntervalCosineEigenvalue n) := by
          dsimp [lambda]
          ring
/-- Reciprocal eigenvalue summand, omitting the zero Neumann mode. -/
def unitIntervalCosineReciprocalEigenvalueTerm (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / unitIntervalCosineEigenvalue n
/-- Reciprocal eigenvalue trace for nonzero cosine modes. -/
def unitIntervalCosineReciprocalEigenvalueTrace : ℝ :=
  ∑' n, unitIntervalCosineReciprocalEigenvalueTerm n
/-- A summable majorant for heat-trace summands: zero mode plus reciprocal spectrum. -/
def unitIntervalCosineHeatTraceMajorant (t : ℝ) (n : ℕ) : ℝ :=
  (if n = 0 then 1 else 0) +
    (1 / (2 * t)) * unitIntervalCosineReciprocalEigenvalueTerm n
/-- Each heat-trace summand is bounded by the zero-mode-plus-reciprocal majorant. -/
lemma unitIntervalCosineHeatTraceTerm_le_majorant {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (-2 * t * unitIntervalCosineEigenvalue n) ≤
      unitIntervalCosineHeatTraceMajorant t n := by
  by_cases hn : n = 0
  · subst n
    simp [unitIntervalCosineHeatTraceMajorant,
      unitIntervalCosineReciprocalEigenvalueTerm, unitIntervalCosineEigenvalue]
  · have hrecip := unitIntervalCosineHeatTraceTerm_le_recipEigen ht hn
    simpa [unitIntervalCosineHeatTraceMajorant,
      unitIntervalCosineReciprocalEigenvalueTerm, hn] using hrecip
/-- The interval cosine heat trace is summable when the reciprocal spectrum is summable. -/
lemma unitIntervalCosineHeatTrace_summable {t : ℝ} (ht : 0 < t)
    (hrecip : Summable unitIntervalCosineReciprocalEigenvalueTerm) :
    Summable fun n => Real.exp (-2 * t * unitIntervalCosineEigenvalue n) := by
  have hrecip_nonneg :
      ∀ n, 0 ≤ unitIntervalCosineReciprocalEigenvalueTerm n := by
    intro n
    by_cases hn : n = 0
    · simp [unitIntervalCosineReciprocalEigenvalueTerm, hn]
    · have hnpos_real : 0 < (n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      have hlambda_pos : 0 < unitIntervalCosineEigenvalue n := by
        dsimp [unitIntervalCosineEigenvalue]
        exact sq_pos_of_pos (mul_pos hnpos_real Real.pi_pos)
      rw [unitIntervalCosineReciprocalEigenvalueTerm, if_neg hn]
      exact div_nonneg zero_le_one hlambda_pos.le
  apply summable_of_sum_le (fun n => Real.exp_nonneg _)
  · intro s
    have hzero :
        (∑ n ∈ s, if n = 0 then (1 : ℝ) else 0) ≤ 1 := by
      by_cases h0 : 0 ∈ s
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro n _hn hn0
          simp [hn0]
        · intro h0not
          exact False.elim (h0not h0)
      · have hsum_zero :
            (∑ n ∈ s, if n = 0 then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro n hn
          have hn0 : n ≠ 0 := by
            intro hn_eq
            exact h0 (hn_eq ▸ hn)
          simp [hn0]
        rw [hsum_zero]
        norm_num
    have hrecip_sum :
        ∑ n ∈ s, unitIntervalCosineReciprocalEigenvalueTerm n ≤
          unitIntervalCosineReciprocalEigenvalueTrace :=
      hrecip.sum_le_tsum s (fun n _hn => hrecip_nonneg n)
    have hscale :
        (∑ n ∈ s,
            (1 / (2 * t)) * unitIntervalCosineReciprocalEigenvalueTerm n) ≤
          (1 / (2 * t)) * unitIntervalCosineReciprocalEigenvalueTrace := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hrecip_sum (by positivity)
    calc
      ∑ n ∈ s, Real.exp (-2 * t * unitIntervalCosineEigenvalue n)
          ≤ ∑ n ∈ s, unitIntervalCosineHeatTraceMajorant t n := by
            exact Finset.sum_le_sum fun n _hn =>
              unitIntervalCosineHeatTraceTerm_le_majorant ht n
      _ = (∑ n ∈ s, if n = 0 then (1 : ℝ) else 0) +
            ∑ n ∈ s,
              (1 / (2 * t)) * unitIntervalCosineReciprocalEigenvalueTerm n := by
            simp [unitIntervalCosineHeatTraceMajorant, Finset.sum_add_distrib]
      _ ≤ 1 + (1 / (2 * t)) * unitIntervalCosineReciprocalEigenvalueTrace :=
            add_le_add hzero hscale
/-- Short-time `L² → L∞` constant for the interval cosine heat model. -/
def unitIntervalCosineHeatL2LinftyConstant : ℝ :=
  Real.sqrt (1 + (1 / 2) * unitIntervalCosineReciprocalEigenvalueTrace)
end
end Chemotaxis.PDE
end


