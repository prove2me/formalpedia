-- Prove2me | solution 1 for SampQueryLB.LSISampling.lemma_8_2
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T06:20:42.936318+00:00
-- url     : https://prove2.me/submissions/58f02d04-9f83-4398-a886-4b000e41c0f0

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

/-!
# Lemma 8.2 — properties of the capped hinge

Zhou, Suzuki, *Towards the Query Complexity of Sampling under Strong Log-Concavity and
Log-Sobolev Inequalities*, arXiv:2611.05813, Definition 8.1 and Lemma 8.2.

With `w = η/t`, the substitution `v = w u` turns the capped hinge into
`h_t(s) = ∫ ĥ_t(s - w u) ϱ(u) du`, an average of translates of the sharp hinge against the
probability density `ϱ`, which vanishes for `|u| ≥ 1`. The proof follows the source:

* averaging preserves evenness, the range `[0, 4t²]` and the Lipschitz constant `2t`;
* where `ĥ_t(s - w u)` is affine in `u` for `|u| < 1`, the average is its value at `u = 0`,
  because `∫ ϱ = 1` and `∫ u ϱ(u) du = 0`;
* `|h_t - ĥ_t| ≤ 2t · w = 2η`;
* `h_t = ĥ_t ∗ ϱ_w` is smooth, and `h_t' = ĥ_t ∗ ϱ_w'` is Lipschitz with constant
  `2t ‖ϱ_w'‖₁ = 2t ‖ϱ'‖₁ / w = 2000 ‖ϱ'‖₁ t²`, which bounds `h_t''`.
-/

open MeasureTheory
open scoped ContDiff Convolution

namespace SampQueryLB.LSISampling.CappedHinge

/-! ## The sharp hinge -/

theorem sharpHinge_of_abs_le {t s : ℝ} (ht : 0 < t) (h : |s| ≤ t) : sharpHinge t s = 0 := by
  unfold sharpHinge
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem sharpHinge_of_mid {t s : ℝ} (h1 : t ≤ |s|) (h2 : |s| ≤ 3 * t) :
    sharpHinge t s = 2 * t * (|s| - t) := by
  unfold sharpHinge
  rw [max_eq_left (by linarith), max_eq_right (by linarith)]
  ring

theorem sharpHinge_of_le_abs {t s : ℝ} (ht : 0 < t) (h : 3 * t ≤ |s|) :
    sharpHinge t s = 4 * t ^ 2 := by
  unfold sharpHinge
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

theorem sharpHinge_neg (t s : ℝ) : sharpHinge t (-s) = sharpHinge t s := by
  unfold sharpHinge
  rw [abs_neg]

theorem sharpHinge_nonneg {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 ≤ sharpHinge t s := by
  rcases le_total |s| t with h | h
  · rw [sharpHinge_of_abs_le ht h]
  · rcases le_total |s| (3 * t) with h' | h'
    · rw [sharpHinge_of_mid h h']
      exact mul_nonneg (by linarith) (by linarith)
    · rw [sharpHinge_of_le_abs ht h']
      positivity

theorem sharpHinge_le {t : ℝ} (ht : 0 < t) (s : ℝ) : sharpHinge t s ≤ 4 * t ^ 2 := by
  rcases le_total |s| t with h | h
  · rw [sharpHinge_of_abs_le ht h]
    positivity
  · rcases le_total |s| (3 * t) with h' | h'
    · rw [sharpHinge_of_mid h h']
      nlinarith
    · rw [sharpHinge_of_le_abs ht h']

/-- The sharp hinge is `2t`-Lipschitz. -/
theorem sharpHinge_lipschitz {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    |sharpHinge t a - sharpHinge t b| ≤ 2 * t * |a - b| := by
  have key : ∀ x y : ℝ,
      |(max (x - t) 0 - max (x - 3 * t) 0) - (max (y - t) 0 - max (y - 3 * t) 0)| ≤ |x - y| := by
    intro x y
    rcases max_cases (x - t) 0 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases max_cases (x - 3 * t) 0 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases max_cases (y - t) 0 with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
    rcases max_cases (y - 3 * t) 0 with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
    rw [h1, h2, h3, h4, abs_le] <;>
    constructor <;>
    cases abs_cases (x - y) <;> linarith
  unfold sharpHinge
  rw [← mul_sub, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * t)]
  exact mul_le_mul_of_nonneg_left ((key |a| |b|).trans (abs_abs_sub_abs_le a b)) (by linarith)

theorem sharpHinge_continuous {t : ℝ} (ht : 0 < t) : Continuous (sharpHinge t) := by
  have hlip : LipschitzWith (Real.toNNReal (2 * t)) (sharpHinge t) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by linarith)]
    exact sharpHinge_lipschitz ht a b
  exact hlip.continuous

/-! ## The smoothing width -/

theorem capWidth_pos {t : ℝ} (ht : 0 < t) : 0 < capWidth t := by
  unfold capWidth eta
  positivity

theorem mul_capWidth {t : ℝ} (ht : 0 < t) : t * capWidth t = eta := by
  unfold capWidth
  field_simp

/-! ## The mollifier -/

variable {ϱ : ℝ → ℝ}

theorem mollifier_eq_zero (hϱ : IsMollifier ϱ) {u : ℝ} (hu : 1 ≤ |u|) : ϱ u = 0 := by
  by_contra h
  have hmem : u ∈ Set.Ioo (-1 : ℝ) 1 := hϱ.support (subset_tsupport ϱ h)
  have : |u| < 1 := abs_lt.mpr ⟨hmem.1, hmem.2⟩
  linarith

theorem mollifier_hasCompactSupport (hϱ : IsMollifier ϱ) : HasCompactSupport ϱ :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport ϱ)
    (hϱ.support.trans Set.Ioo_subset_Icc_self)

theorem mollifier_integrable (hϱ : IsMollifier ϱ) : Integrable ϱ :=
  hϱ.smooth.continuous.integrable_of_hasCompactSupport (mollifier_hasCompactSupport hϱ)

theorem mollifier_integrable_id_mul (hϱ : IsMollifier ϱ) : Integrable (fun u => u * ϱ u) := by
  have hc : Continuous (fun u : ℝ => u * ϱ u) := continuous_id.mul hϱ.smooth.continuous
  exact hc.integrable_of_hasCompactSupport
    ((mollifier_hasCompactSupport hϱ).mul_left (f := fun u : ℝ => u))

/-- The first moment of an even mollifier vanishes. -/
theorem mollifier_integral_id_mul (hϱ : IsMollifier ϱ) : ∫ u, u * ϱ u = 0 := by
  have h : ∫ u : ℝ, -u * ϱ (-u) = ∫ u, u * ϱ u :=
    integral_neg_eq_self (fun u : ℝ => u * ϱ u) volume
  have h2 : ∫ u : ℝ, -u * ϱ (-u) = -∫ u, u * ϱ u := by
    rw [← integral_neg]
    congr 1
    ext u
    rw [hϱ.even]
    ring
  linarith

/-- If `G` is affine on `(-1, 1)`, its average against the mollifier is its value at `0`. -/
theorem integral_eq_of_affine (hϱ : IsMollifier ϱ) {G : ℝ → ℝ} {c m : ℝ}
    (h : ∀ u, |u| < 1 → G u = c + m * u) : ∫ u, G u * ϱ u = c := by
  have h1 : ∀ u, G u * ϱ u = c * ϱ u + m * (u * ϱ u) := by
    intro u
    by_cases hu : |u| < 1
    · rw [h u hu]
      ring
    · rw [mollifier_eq_zero hϱ (not_lt.mp hu)]
      ring
  simp_rw [h1]
  rw [integral_add ((mollifier_integrable hϱ).const_mul c)
    ((mollifier_integrable_id_mul hϱ).const_mul m), integral_const_mul, integral_const_mul,
    hϱ.integral, mollifier_integral_id_mul hϱ]
  ring

/-! ## Averages against a kernel -/

theorem integrable_mul_kernel {F ψ : ℝ → ℝ} (hF : Continuous F) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (s w : ℝ) : Integrable (fun u => F (s - w * u) * ψ u) := by
  have hcont : Continuous (fun u => F (s - w * u) * ψ u) :=
    (hF.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul hψ
  exact hcont.integrable_of_hasCompactSupport (hc.mul_left (f := fun u => F (s - w * u)))

/-- The substitution `v = w u`. -/
theorem integral_rescale (F ψ : ℝ → ℝ) {w : ℝ} (hw : 0 < w) (s : ℝ) :
    ∫ v, F (s - v) * (1 / w * ψ (v / w)) = ∫ u, F (s - w * u) * ψ u := by
  have h1 := Measure.integral_comp_div (fun u => F (s - w * u) * ψ u) w
  have h2 : ∀ v : ℝ, F (s - v) * (1 / w * ψ (v / w)) =
      1 / w * (F (s - w * (v / w)) * ψ (v / w)) := by
    intro v
    have hv : w * (v / w) = v := by field_simp
    rw [hv]
    ring
  simp_rw [h2]
  rw [integral_const_mul, h1, abs_of_pos hw, smul_eq_mul]
  field_simp

/-- Averaging translates of an `L`-Lipschitz function against a kernel `ψ` gives a function
that is Lipschitz with constant `L ‖ψ‖₁`. -/
theorem integral_kernel_lipschitz {F ψ : ℝ → ℝ} {L : ℝ} (hF : Continuous F)
    (hL : ∀ a b, |F a - F b| ≤ L * |a - b|) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (w a b : ℝ) :
    |(∫ u, F (a - w * u) * ψ u) - ∫ u, F (b - w * u) * ψ u| ≤ L * |a - b| * ∫ u, |ψ u| := by
  rw [← integral_sub (integrable_mul_kernel hF hψ hc a w) (integrable_mul_kernel hF hψ hc b w),
    ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hψ.integrable_of_hasCompactSupport hc).abs.const_mul _)
    (Filter.Eventually.of_forall fun u => ?_)
  rw [← sub_mul, Real.norm_eq_abs, abs_mul]
  have h := hL (a - w * u) (b - w * u)
  rw [show a - w * u - (b - w * u) = a - b by ring] at h
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-! ## The capped hinge as an average of translates of the sharp hinge -/

theorem hinge_eq (ϱ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    hinge ϱ t s = ∫ u, sharpHinge t (s - capWidth t * u) * ϱ u := by
  unfold hinge
  exact integral_rescale (sharpHinge t) ϱ (capWidth_pos ht) s

theorem hinge_even (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    hinge ϱ t (-s) = hinge ϱ t s := by
  rw [hinge_eq ϱ ht, hinge_eq ϱ ht,
    ← integral_neg_eq_self (fun u => sharpHinge t (-s - capWidth t * u) * ϱ u) volume]
  congr 1
  ext u
  rw [show -s - capWidth t * -u = -(s - capWidth t * u) by ring, sharpHinge_neg, hϱ.even]

theorem hinge_nonneg (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 ≤ hinge ϱ t s := by
  rw [hinge_eq ϱ ht]
  exact integral_nonneg fun u => mul_nonneg (sharpHinge_nonneg ht _) (hϱ.nonneg u)

theorem hinge_le (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    hinge ϱ t s ≤ 4 * t ^ 2 := by
  rw [hinge_eq ϱ ht]
  calc ∫ u, sharpHinge t (s - capWidth t * u) * ϱ u
      ≤ ∫ u, 4 * t ^ 2 * ϱ u :=
        integral_mono
          (integrable_mul_kernel (sharpHinge_continuous ht) hϱ.smooth.continuous
            (mollifier_hasCompactSupport hϱ) s _)
          ((mollifier_integrable hϱ).const_mul _)
          (fun u => mul_le_mul_of_nonneg_right (sharpHinge_le ht _) (hϱ.nonneg u))
    _ = 4 * t ^ 2 := by rw [integral_const_mul, hϱ.integral, mul_one]

/-- For `|u| < 1` the point `s - w u` stays within `w` of `s`. -/
theorem capWidth_mul_bounds {t u : ℝ} (ht : 0 < t) (hu : |u| < 1) :
    -capWidth t < capWidth t * u ∧ capWidth t * u < capWidth t := by
  have hw := capWidth_pos ht
  obtain ⟨hu1, hu2⟩ := abs_lt.mp hu
  constructor <;> nlinarith

theorem hinge_eq_zero (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) {s : ℝ}
    (hs : |s| ≤ t - capWidth t) : hinge ϱ t s = 0 := by
  rw [hinge_eq ϱ ht]
  refine integral_eq_of_affine hϱ (c := 0) (m := 0) fun u hu => ?_
  obtain ⟨hwu1, hwu2⟩ := capWidth_mul_bounds ht hu
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  rw [sharpHinge_of_abs_le ht (abs_le.mpr ⟨by linarith, by linarith⟩)]
  ring

theorem hinge_eq_mid_of_nonneg (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) {s : ℝ}
    (h1 : t + capWidth t ≤ s) (h2 : s ≤ 3 * t - capWidth t) :
    hinge ϱ t s = 2 * t * (s - t) := by
  rw [hinge_eq ϱ ht]
  refine integral_eq_of_affine hϱ (c := 2 * t * (s - t)) (m := -(2 * t * capWidth t))
    fun u hu => ?_
  obtain ⟨hwu1, hwu2⟩ := capWidth_mul_bounds ht hu
  have hpos : 0 ≤ s - capWidth t * u := by linarith
  rw [sharpHinge_of_mid (by rw [abs_of_nonneg hpos]; linarith)
    (by rw [abs_of_nonneg hpos]; linarith), abs_of_nonneg hpos]
  ring

theorem hinge_eq_mid (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) {s : ℝ}
    (h1 : t + capWidth t ≤ |s|) (h2 : |s| ≤ 3 * t - capWidth t) :
    hinge ϱ t s = 2 * t * (|s| - t) := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs] at h1 h2 ⊢
    exact hinge_eq_mid_of_nonneg hϱ ht h1 h2
  · rw [abs_of_nonpos hs] at h1 h2 ⊢
    rw [← hinge_even hϱ ht s]
    exact hinge_eq_mid_of_nonneg hϱ ht h1 h2

theorem hinge_eq_top (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) {s : ℝ}
    (hs : 3 * t + capWidth t ≤ |s|) : hinge ϱ t s = 4 * t ^ 2 := by
  rw [hinge_eq ϱ ht]
  refine integral_eq_of_affine hϱ (c := 4 * t ^ 2) (m := 0) fun u hu => ?_
  obtain ⟨hwu1, hwu2⟩ := capWidth_mul_bounds ht hu
  have habs : 3 * t ≤ |s - capWidth t * u| := by
    rcases le_total 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at hs
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos h0] at hs
      rw [abs_of_nonpos (by linarith)]
      linarith
  rw [sharpHinge_of_le_abs ht habs]
  ring

theorem hinge_sub_sharpHinge (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta := by
  have hw := capWidth_pos ht
  have hI := integrable_mul_kernel (sharpHinge_continuous ht) hϱ.smooth.continuous
    (mollifier_hasCompactSupport hϱ) s (capWidth t)
  calc |hinge ϱ t s - sharpHinge t s|
      = ‖∫ u, (sharpHinge t (s - capWidth t * u) - sharpHinge t s) * ϱ u‖ := by
        rw [Real.norm_eq_abs, hinge_eq ϱ ht]
        congr 1
        simp_rw [sub_mul]
        rw [integral_sub hI ((mollifier_integrable hϱ).const_mul _), integral_const_mul,
          hϱ.integral, mul_one]
    _ ≤ ∫ u, 2 * eta * ϱ u := by
        refine norm_integral_le_of_norm_le ((mollifier_integrable hϱ).const_mul _)
          (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hϱ.nonneg u)]
        by_cases hu : |u| < 1
        · refine mul_le_mul_of_nonneg_right ?_ (hϱ.nonneg u)
          calc |sharpHinge t (s - capWidth t * u) - sharpHinge t s|
              ≤ 2 * t * |s - capWidth t * u - s| := sharpHinge_lipschitz ht _ _
            _ = 2 * t * (capWidth t * |u|) := by
                rw [show s - capWidth t * u - s = -(capWidth t * u) by ring, abs_neg, abs_mul,
                  abs_of_pos hw]
            _ ≤ 2 * t * (capWidth t * 1) := by gcongr
            _ = 2 * eta := by rw [mul_one, mul_assoc, mul_capWidth ht]
        · rw [mollifier_eq_zero hϱ (not_lt.mp hu), mul_zero, mul_zero]
    _ = 2 * eta := by rw [integral_const_mul, hϱ.integral, mul_one]

/-- The capped hinge is `2t`-Lipschitz. -/
theorem hinge_lipschitz (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    |hinge ϱ t a - hinge ϱ t b| ≤ 2 * t * |a - b| := by
  rw [hinge_eq ϱ ht, hinge_eq ϱ ht]
  have h := integral_kernel_lipschitz (sharpHinge_continuous ht) (sharpHinge_lipschitz ht)
    hϱ.smooth.continuous (mollifier_hasCompactSupport hϱ) (capWidth t) a b
  have hint : ∫ u, |ϱ u| = 1 := by
    rw [← hϱ.integral]
    congr 1
    ext u
    exact abs_of_nonneg (hϱ.nonneg u)
  rw [hint, mul_one] at h
  exact h

theorem abs_deriv_hinge_le (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    |deriv (hinge ϱ t) s| ≤ 2 * t := by
  rw [← Real.norm_eq_abs]
  refine norm_deriv_le_of_lip' (by linarith) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hinge_lipschitz hϱ ht x s

/-! ## Smoothness and the second derivative -/

/-- The rescaled mollifier `ϱ_w(v) = (1/w) ϱ(v/w)`. -/
noncomputable def kernel (ϱ : ℝ → ℝ) (w : ℝ) (v : ℝ) : ℝ := 1 / w * ϱ (v / w)

theorem kernel_contDiff (hϱ : IsMollifier ϱ) (w : ℝ) : ContDiff ℝ ∞ (kernel ϱ w) := by
  unfold kernel
  exact contDiff_const.mul (hϱ.smooth.comp (contDiff_id.div_const w))

theorem kernel_hasCompactSupport (hϱ : IsMollifier ϱ) {w : ℝ} (hw : 0 < w) :
    HasCompactSupport (kernel ϱ w) := by
  refine HasCompactSupport.intro (K := Set.Icc (-w) w) isCompact_Icc fun v hv => ?_
  unfold kernel
  have h1 : 1 ≤ |v / w| := by
    rw [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]
    by_contra hcon
    obtain ⟨hv1, hv2⟩ := abs_lt.mp (not_le.mp hcon)
    exact hv ⟨hv1.le, hv2.le⟩
  rw [mollifier_eq_zero hϱ h1, mul_zero]

theorem deriv_kernel (hϱ : IsMollifier ϱ) (w v : ℝ) :
    deriv (kernel ϱ w) v = 1 / w * (1 / w * deriv ϱ (v / w)) := by
  have hd : HasDerivAt ϱ (deriv ϱ (v / w)) (v / w) :=
    (hϱ.smooth.differentiable (by simp)).differentiableAt.hasDerivAt
  have h := (hd.comp v ((hasDerivAt_id v).div_const w)).const_mul (1 / w)
  have h' : HasDerivAt (kernel ϱ w) (1 / w * (deriv ϱ (v / w) * (1 / w))) v := h
  rw [h'.deriv]
  ring

/-- The capped hinge is the convolution `ĥ_t ∗ ϱ_w`. -/
theorem hinge_eq_convolution (ϱ : ℝ → ℝ) (t : ℝ) :
    hinge ϱ t = (sharpHinge t) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (kernel ϱ (capWidth t)) := by
  ext s
  rw [convolution_mul_swap]
  rfl

theorem hinge_contDiff (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (hinge ϱ t) := by
  rw [hinge_eq_convolution]
  exact (kernel_hasCompactSupport hϱ (capWidth_pos ht)).contDiff_convolution_right _
    (sharpHinge_continuous ht).locallyIntegrable (kernel_contDiff hϱ _)

/-- `h_t' = ĥ_t ∗ ϱ_w'`, written after the substitution `v = w u`. -/
theorem deriv_hinge_eq (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    deriv (hinge ϱ t) s =
      1 / capWidth t * ∫ u, sharpHinge t (s - capWidth t * u) * deriv ϱ u := by
  have hw := capWidth_pos ht
  have h := (HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (μ := volume) (sharpHinge_continuous ht).locallyIntegrable
    (kernel_hasCompactSupport hϱ hw) ((kernel_contDiff hϱ _).of_le (by simp)) s).deriv
  rw [← hinge_eq_convolution, convolution_mul_swap] at h
  rw [h, ← integral_rescale (sharpHinge t) (deriv ϱ) hw s, ← integral_const_mul]
  congr 1
  ext v
  rw [deriv_kernel hϱ]
  ring

theorem abs_deriv_deriv_hinge_le (hϱ : IsMollifier ϱ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    |deriv (deriv (hinge ϱ t)) s| ≤ (2000 * ∫ u, |deriv ϱ u|) * t ^ 2 := by
  have hw := capWidth_pos ht
  have hK : 0 ≤ ∫ u, |deriv ϱ u| := integral_nonneg fun u => abs_nonneg _
  rw [← Real.norm_eq_abs]
  refine norm_deriv_le_of_lip' (by positivity) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, deriv_hinge_eq hϱ ht, deriv_hinge_eq hϱ ht, ← mul_sub,
    abs_mul, abs_of_pos (by positivity : 0 < 1 / capWidth t)]
  have h := integral_kernel_lipschitz (sharpHinge_continuous ht) (sharpHinge_lipschitz ht)
    (hϱ.smooth.continuous_deriv (by simp)) (mollifier_hasCompactSupport hϱ).deriv
    (capWidth t) x s
  calc 1 / capWidth t * |(∫ u, sharpHinge t (x - capWidth t * u) * deriv ϱ u) -
          ∫ u, sharpHinge t (s - capWidth t * u) * deriv ϱ u|
      ≤ 1 / capWidth t * (2 * t * |x - s| * ∫ u, |deriv ϱ u|) := by gcongr
    _ = (2000 * ∫ u, |deriv ϱ u|) * t ^ 2 * |x - s| := by
        unfold capWidth eta
        field_simp
        ring

end SampQueryLB.LSISampling.CappedHinge

open SampQueryLB.LSISampling SampQueryLB.LSISampling.CappedHinge

theorem solution (ϱ : ℝ → ℝ) (hϱ : IsMollifier ϱ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 4 ≤ t →
      ContDiff ℝ ∞ (hinge ϱ t) ∧
      (∀ s, hinge ϱ t (-s) = hinge ϱ t s) ∧
      (∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) ∧
      (∀ s, |s| ≤ t - capWidth t → hinge ϱ t s = 0) ∧
      (∀ s, t + capWidth t ≤ |s| → |s| ≤ 3 * t - capWidth t → hinge ϱ t s = 2 * t * (|s| - t)) ∧
      (∀ s, 3 * t + capWidth t ≤ |s| → hinge ϱ t s = 4 * t ^ 2) ∧
      (∀ s, |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta) ∧
      (∀ s, |deriv (hinge ϱ t) s| ≤ 2 * t) ∧
      (∀ s, |deriv (deriv (hinge ϱ t)) s| ≤ C * t ^ 2) := by
  have hK : 0 ≤ ∫ u, |deriv ϱ u| := integral_nonneg fun u => abs_nonneg _
  refine ⟨2000 * (∫ u, |deriv ϱ u|) + 1, by linarith, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  refine ⟨hinge_contDiff hϱ ht0, hinge_even hϱ ht0,
    fun s => ⟨hinge_nonneg hϱ ht0 s, hinge_le hϱ ht0 s⟩,
    fun s hs => hinge_eq_zero hϱ ht0 hs, fun s h1 h2 => hinge_eq_mid hϱ ht0 h1 h2,
    fun s hs => hinge_eq_top hϱ ht0 hs, hinge_sub_sharpHinge hϱ ht0,
    abs_deriv_hinge_le hϱ ht0, fun s => ?_⟩
  refine (abs_deriv_deriv_hinge_le hϱ ht0 s).trans ?_
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith
