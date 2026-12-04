-- Prove2me | solution 1 for FractionalTorusHeatTrace.mainardiWright_eq_subordinator_pushforward_and_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T15:52:49.055755+00:00
-- url     : https://prove2.me/submissions/5ab2efa6-78bc-46e5-b750-8f1c0b6842d5

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
import Theorems.hex_92.hex_cc.Thm_FractionalTorusHeatTrace_stableSubordinator_fourier_density_and_ray_rotation
import Theorems.hex_1a.hex_a8.Thm_FractionalTorusHeatTrace_exists_unique_stableSubordinatorMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FractionalTorusHeatTrace

/-- Lift a real `HasDerivAt` through `Complex.ofReal : ℝ → ℂ`. -/
private lemma hasDerivAt_ofReal_comp_9A {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def] using h

/-- Chain rule for `Complex.exp ∘ g` with real variable `g : ℝ → ℂ`. -/
private lemma hasDerivAt_cexp_comp_real_9A {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ => Complex.exp (g t)) (Complex.exp (g x) * g') x := by
  have h1 : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (g x))).restrictScalars ℝ)
      (g x) :=
    (Complex.hasDerivAt_exp (g x)).hasFDerivAt.restrictScalars ℝ
  have h2 := (h1.comp x hg.hasFDerivAt).hasDerivAt
  refine h2.congr_deriv ?_
  simp [mul_comm]

/-- Euler's formula for `exp (-I * x)` with real `x`. -/
private lemma cexp_neg_I_mul_real_9A (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
  rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- Real-valued MVT constancy on `[a, b]` lifted to `ℂ`. -/
private lemma complex_eq_of_continuousOn_Icc_hasDerivAt_zero_9A
    {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  have hre : (f b).re = (f a).re := by
    have hcont_re : ContinuousOn (fun x => (f x).re) (Set.Icc a b) :=
      Complex.continuous_re.comp_continuousOn hcont
    have hderiv_re : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (f t).re) 0 x := by
      intro x hx
      have h := (Complex.reCLM.hasFDerivAt.comp x (hderiv x hx).hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using h
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => (f t).re)
      (fun _ => (0 : ℝ)) hab hcont_re hderiv_re
    have h0 : ((f b).re - (f a).re) / (b - a) = 0 := hslope.symm
    have hsub : (f b).re - (f a).re = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  have him : (f b).im = (f a).im := by
    have hcont_im : ContinuousOn (fun x => (f x).im) (Set.Icc a b) :=
      Complex.continuous_im.comp_continuousOn hcont
    have hderiv_im : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (f t).im) 0 x := by
      intro x hx
      have h := (Complex.imCLM.hasFDerivAt.comp x (hderiv x hx).hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using h
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => (f t).im)
      (fun _ => (0 : ℝ)) hab hcont_im hderiv_im
    have h0 : ((f b).im - (f a).im) / (b - a) = 0 := hslope.symm
    have hsub : (f b).im - (f a).im = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  exact Complex.ext hre him

/-- Euler reflection identity for all `x > 0` (including positive integers where both sides are `0`):
`Γ(x) * sin(π x) / π = (Γ(1 - x))⁻¹`. -/
private lemma gamma_one_sub_inv_9A (x : ℝ) (hx : 0 < x) :
    Real.Gamma x * Real.sin (Real.pi * x) / Real.pi = (Real.Gamma (1 - x))⁻¹ := by
  by_cases hsin : Real.sin (Real.pi * x) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hxk : x = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hk_pos : 1 ≤ k := by
      have h0 : (0 : ℝ) < (k : ℝ) := by linarith
      have h1 : (0 : ℤ) < k := by exact_mod_cast h0
      omega
    have hk_nat : 1 - x = -(((k - 1).toNat : ℕ) : ℝ) := by
      have hsub : (k - 1 : ℤ) = ((k - 1).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have hcast : (k : ℝ) - 1 = (((k - 1).toNat : ℕ) : ℝ) := by exact_mod_cast hsub
      linarith
    rw [hsin, mul_zero, zero_div, hk_nat, Real.Gamma_neg_nat_eq_zero, inv_zero]
  · have href := Real.Gamma_mul_Gamma_one_sub x
    have hΓne : Real.Gamma (1 - x) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at href
      exact div_ne_zero Real.pi_ne_zero hsin href.symm
    have hΓx : Real.Gamma x = Real.pi / (Real.sin (Real.pi * x) * Real.Gamma (1 - x)) := by
      have h1 : Real.Gamma x = (Real.pi / Real.sin (Real.pi * x)) / Real.Gamma (1 - x) :=
        eq_div_of_mul_eq hΓne href
      rw [h1, div_div]
    rw [hΓx]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp

/-- Integrability of `x ↦ exp (-x) * x^(s - 1)` on `(0, ∞)` for `s > 0`. -/
private lemma integrableOn_gamma_integrand_9A (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) volume :=
    ((Real.continuous_exp.measurable.comp measurable_neg).mul
      (measurable_id.pow_const (s - 1))).aestronglyMeasurable
  have hint_Ioc : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (s - 1)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))]
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.rpow_nonneg hx0.le (s - 1)]
  have hint_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 1) volume := by
    obtain ⟨N, hN⟩ := exists_nat_ge (s + 1)
    have hdom : IntegrableOn (fun x : ℝ => (N.factorial : ℝ) * x ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        (N.factorial : ℝ)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx1 : 1 ≤ x := le_of_lt hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))]
    have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
      have hterm := Finset.single_le_sum
        (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg i.factorial))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
      exact hterm.trans hsum
    have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
      rw [Real.exp_neg]
      have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
        div_pos (pow_pos hx0 N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
      simpa [inv_div] using inv_anti₀ hpos hexp_ge
    calc
      Real.exp (-x) * x ^ (s - 1)
          ≤ ((N.factorial : ℝ) / x ^ N) * x ^ (s - 1) :=
            mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hx0.le (s - 1))
      _ = (N.factorial : ℝ) * (x ^ (s - 1) / x ^ (N : ℝ)) := by
            rw [Real.rpow_natCast]; ring
      _ = (N.factorial : ℝ) * x ^ (s - 1 - (N : ℝ)) := by
            rw [← Real.rpow_sub hx0]
      _ ≤ (N.factorial : ℝ) * x ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
              (Nat.cast_nonneg N.factorial)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  exact hint_Ioc.union hint_Ioi

private lemma lintegral_gamma_integrand_9A (s : ℝ) (hs : 0 < s) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * x ^ (s - 1)) =
      ENNReal.ofReal (Real.Gamma s) := by
  rw [Real.Gamma_eq_integral hs]
  exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_gamma_integrand_9A s hs)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      have hx0 : 0 < x := hx
      exact mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))).symm

/-- Scaled Gamma integral: `∫ x in (0, ∞), exp (-c * x) * x^(s - 1) = Γ(s) * c^(-s)`. -/
private lemma integral_exp_neg_mul_rpow_9A (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x) * x ^ (s - 1)) (Set.Ioi 0) volume ∧
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (s - 1) = Real.Gamma s * c ^ (-s) := by
  have himg : (fun x : ℝ => c * x) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 : 0 < x := hx
      exact mul_pos hc hx0
    · intro hy
      have hy0 : 0 < y := hy
      exact ⟨y / c, div_pos hy0 hc, mul_div_cancel₀ y hc.ne'⟩
  have hf' : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => c * u) c (Set.Ioi 0) x := by
    intro x _
    exact ((hasDerivAt_id x).const_mul c).hasDerivWithinAt.congr_deriv (by ring)
  have hinj : Set.InjOn (fun x : ℝ => c * x) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => mul_left_cancel₀ hc.ne' h
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun y : ℝ => ENNReal.ofReal (Real.exp (-y) * y ^ (s - 1)))
  rw [himg, lintegral_gamma_integrand_9A s hs] at hjac
  have hstep :
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal |c| * ENNReal.ofReal (Real.exp (-(c * x)) * (c * x) ^ (s - 1)) =
      ENNReal.ofReal (c ^ s) *
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * x) * x ^ (s - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx0 : 0 < x := hx
    dsimp only
    rw [abs_of_pos hc, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le s),
      Real.mul_rpow hc.le hx0.le, neg_mul]
    congr 1
    have hcp : c * c ^ (s - 1) = c ^ s := by
      conv_lhs => lhs; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hc, show (1 : ℝ) + (s - 1) = s by ring]
    calc
      c * (Real.exp (-(c * x)) * (c ^ (s - 1) * x ^ (s - 1)))
          = (c * c ^ (s - 1)) * (Real.exp (-(c * x)) * x ^ (s - 1)) := by ring
      _ = c ^ s * (Real.exp (-(c * x)) * x ^ (s - 1)) := by rw [hcp]
  rw [hstep] at hjac
  have hlint :
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * x) * x ^ (s - 1)) =
      ENNReal.ofReal (Real.Gamma s * c ^ (-s)) := by
    have hmul := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (c ^ (-s)) * z) hjac.symm
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le (-s)),
      ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le (-s)), mul_comm (c ^ (-s))] at hmul
    exact hmul
  have hnonneg : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ Real.exp (-c * x) * x ^ (s - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      have hx0 : 0 < x := hx
      exact mul_nonneg (Real.exp_pos (-c * x)).le (Real.rpow_nonneg hx0.le (s - 1))
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-c * x) * x ^ (s - 1)) (Set.Ioi 0) volume := by
    refine ⟨((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      (measurable_id.pow_const (s - 1))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hlint]
    exact ENNReal.ofReal_lt_top
  have hval : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (s - 1) = Real.Gamma s * c ^ (-s) := by
    have h := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [hlint] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg)
      (mul_nonneg (Real.Gamma_pos_of_pos hs).le (Real.rpow_nonneg hc.le (-s)))).mp h
  exact ⟨hint, hval⟩

/-- Stretched-exponential integrability `r ↦ exp (-c * r^β)` on `(0, ∞)` for `β, c > 0`. -/
private lemma integrableOn_exp_neg_rpow_9A (β c : ℝ) (hβ : 0 < β) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => Real.exp (-c * r ^ β)) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun r : ℝ => Real.exp (-c * r ^ β)) volume :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.pow_const β))).aestronglyMeasurable
  have hint_Ioc : IntegrableOn (fun r : ℝ => Real.exp (-c * r ^ β)) (Set.Ioc 0 1) volume := by
    refine (integrableOn_const (C := (1 : ℝ))
      (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (hC := by simp)).mono' hmeas.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    have hr0 : 0 < r := hr.1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-c * r ^ β))]
    exact Real.exp_le_one_iff.mpr (by
      rw [neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hc.le (Real.rpow_nonneg hr0.le β)))
  have hint_Ioi : IntegrableOn (fun r : ℝ => Real.exp (-c * r ^ β)) (Set.Ioi 1) volume := by
    obtain ⟨N, hN⟩ := exists_nat_ge (2 / β)
    have hNβ : 2 ≤ (N : ℝ) * β := (div_le_iff₀ hβ).mp hN
    have hdom : IntegrableOn (fun r : ℝ => ((N.factorial : ℝ) / c ^ N) * r ^ (-2 : ℝ))
        (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    have hr1 : 1 ≤ r := le_of_lt hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-c * r ^ β))]
    set x : ℝ := c * r ^ β
    have hx0 : 0 < x := mul_pos hc (Real.rpow_pos_of_pos hr0 β)
    have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
      have hterm := Finset.single_le_sum
        (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg i.factorial))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
      exact hterm.trans hsum
    have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
      rw [Real.exp_neg]
      have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
        div_pos (pow_pos hx0 N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
      simpa [inv_div] using inv_anti₀ hpos hexp_ge
    have hxN : x ^ N = c ^ N * r ^ ((N : ℝ) * β) := by
      dsimp [x]
      rw [mul_pow, ← Real.rpow_natCast (r ^ β) N, ← Real.rpow_mul hr0.le, mul_comm β (N : ℝ)]
    have hneg_eq : Real.exp (-c * r ^ β) = Real.exp (-x) := by dsimp [x]; congr 1; ring
    rw [hneg_eq]
    calc
      Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := hexp_le
      _ = ((N.factorial : ℝ) / c ^ N) * (1 / r ^ ((N : ℝ) * β)) := by rw [hxN]; ring
      _ = ((N.factorial : ℝ) / c ^ N) * r ^ (-((N : ℝ) * β)) := by
            rw [one_div, ← Real.rpow_neg hr0.le]
      _ ≤ ((N.factorial : ℝ) / c ^ N) * r ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
              (div_nonneg (Nat.cast_nonneg N.factorial) (pow_nonneg hc.le N))
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  exact hint_Ioc.union hint_Ioi

/-- Integrability of `r ↦ r^q * exp (-c * r + r^β)` on `(0, ∞)` for `q ≥ 0`, `c > 0`, `0 < β < 1`. -/
private lemma integrableOn_rpow_mul_exp_neg_mul_add_rpow_9A
    (q c β : ℝ) (hq : 0 ≤ q) (hc : 0 < c) (hβ0 : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (fun r : ℝ => r ^ q * Real.exp (-c * r + r ^ β)) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ q * Real.exp (-c * r + r ^ β)) volume :=
    ((measurable_id.pow_const q).mul
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul measurable_id).add (measurable_id.pow_const β)))).aestronglyMeasurable
  let R₀ : ℝ := max 1 ((2 / c) ^ ((1 - β)⁻¹))
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left 1 ((2 / c) ^ ((1 - β)⁻¹))
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  have hint_Ioc : IntegrableOn (fun r : ℝ => r ^ q * Real.exp (-c * r + r ^ β))
      (Set.Ioc 0 R₀) volume := by
    have hdom : IntegrableOn (fun _ : ℝ => R₀ ^ q * Real.exp (R₀ ^ β)) (Set.Ioc 0 R₀) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    have hr0 : 0 < r := hr.1
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le q) (Real.exp_pos (-c * r + r ^ β)).le)]
    have h1 : r ^ q ≤ R₀ ^ q := Real.rpow_le_rpow hr0.le hr.2 hq
    have h2 : Real.exp (-c * r + r ^ β) ≤ Real.exp (R₀ ^ β) := by
      refine Real.exp_le_exp.mpr ?_
      have hrβ : r ^ β ≤ R₀ ^ β := Real.rpow_le_rpow hr0.le hr.2 hβ0.le
      nlinarith
    exact mul_le_mul h1 h2 (Real.exp_pos (-c * r + r ^ β)).le (Real.rpow_nonneg hR₀_pos.le q)
  have hint_Ioi : IntegrableOn (fun r : ℝ => r ^ q * Real.exp (-c * r + r ^ β))
      (Set.Ioi R₀) volume := by
    have hdom_all : IntegrableOn (fun r : ℝ => Real.exp (-(c / 2) * r) * r ^ ((q + 1) - 1))
        (Set.Ioi 0) volume :=
      (integral_exp_neg_mul_rpow_9A (q + 1) (c / 2) (by linarith) (half_pos hc)).1
    have hdom : IntegrableOn (fun r : ℝ => Real.exp (-(c / 2) * r) * r ^ ((q + 1) - 1))
        (Set.Ioi R₀) volume :=
      hdom_all.mono_set (fun r hr => lt_trans hR₀_pos hr)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    have hr0 : 0 < r := lt_trans hR₀_pos hr
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le q) (Real.exp_pos (-c * r + r ^ β)).le),
      show (q + 1) - 1 = q by ring, mul_comm (Real.exp (-(c / 2) * r))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hr0.le q)
    have hpow_ge : 2 / c ≤ r ^ (1 - β) := by
      have h1 : (2 / c) ^ ((1 - β)⁻¹) ≤ r := le_trans (le_max_right 1 _) hr.le
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos two_pos hc).le ((1 - β)⁻¹))
        h1 (by linarith : 0 ≤ 1 - β)
      rwa [← Real.rpow_mul (div_pos two_pos hc).le, inv_mul_cancel₀ (by linarith),
        Real.rpow_one] at h2
    have hr_mul : r ^ β * r ^ (1 - β) = r := by
      rw [← Real.rpow_add hr0, show β + (1 - β) = 1 by ring, Real.rpow_one]
    have hstep : r ^ β ≤ (c / 2) * r := by
      have h1 := mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg hr0.le β)
      rw [hr_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (half_pos hc).le
      have h3 : (c / 2) * (r ^ β * (2 / c)) = r ^ β := by
        have hcne : c ≠ 0 := hc.ne'
        field_simp
      linarith
    linarith
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := R₀) hR₀_pos.le]
  exact hint_Ioc.union hint_Ioi

/-- Elementary factorial lower bound: `q^k * q! ≤ (q + k)!` for all `q, k : ℕ`. -/
private lemma pow_mul_factorial_le_factorial_add_9A (q : ℕ) :
    ∀ k : ℕ, q ^ k * q.factorial ≤ (q + k).factorial
  | 0 => by simp
  | k + 1 => by
    have ih := pow_mul_factorial_le_factorial_add_9A q k
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- Elementary Gamma upper bound without Stirling: for `0 < a ≤ s`,
`Γ(s) ≤ (2 / a) * (Nat.floor s + 1)!`. -/
private lemma gamma_le_two_div_mul_factorial_floor_succ_9A (a s : ℝ) (ha : 0 < a) (has : a ≤ s) :
    Real.Gamma s ≤ (2 / a) * (((Nat.floor s + 1).factorial : ℕ) : ℝ) := by
  have hs : 0 < s := lt_of_lt_of_le ha has
  let n : ℕ := Nat.floor s + 1
  have hsn : s ≤ (n : ℝ) := by
    dsimp [n]; exact_mod_cast (Nat.lt_floor_add_one s).le
  have hs1_pos : 0 < s + 1 := by linarith
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  have hints := integrableOn_gamma_integrand_9A (s + 1) hs1_pos
  have hint1 := integrableOn_gamma_integrand_9A 1 one_pos
  have hintn := integrableOn_gamma_integrand_9A ((n : ℝ) + 1) hn1_pos
  have hΓ_add : Real.Gamma (s + 1) ≤ (1 : ℝ) + (n.factorial : ℝ) := by
    have h1 : Real.Gamma (1 : ℝ) = 1 := Real.Gamma_one
    have h2 : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
    have hΓ_int : Real.Gamma (s + 1) ≤ Real.Gamma (1 : ℝ) + Real.Gamma ((n : ℝ) + 1) := by
      rw [Real.Gamma_eq_integral hs1_pos, Real.Gamma_eq_integral one_pos,
        Real.Gamma_eq_integral hn1_pos, ← integral_add hint1 hintn]
      refine integral_mono_ae hints (hint1.add hintn)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      have hu0 : 0 < u := hu
      have h1s : s + 1 - 1 = s := by ring
      have h1n : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
      dsimp only
      rw [h1s, h1n, sub_self, Real.rpow_zero, mul_one]
      by_cases hu1 : u ≤ 1
      · have hle : u ^ s ≤ 1 := Real.rpow_le_one hu0.le hu1 hs.le
        have hpos1 : 0 ≤ Real.exp (-u) * u ^ (n : ℝ) :=
          mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg hu0.le (n : ℝ))
        have hcmp : Real.exp (-u) * u ^ s ≤ Real.exp (-u) * 1 :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos (-u)).le
        linarith
      · push Not at hu1
        have hle : u ^ s ≤ u ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hsn
        have hpos1 : 0 ≤ Real.exp (-u) * 1 := by positivity
        have hcmp : Real.exp (-u) * u ^ s ≤ Real.exp (-u) * u ^ (n : ℝ) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos (-u)).le
        linarith
    linarith [hΓ_int, h1, h2]
  have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hΓs_eq : Real.Gamma s = Real.Gamma (s + 1) / s := by
    rw [Real.Gamma_add_one hs.ne', mul_div_cancel_left₀ _ hs.ne']
  rw [hΓs_eq]
  calc
    Real.Gamma (s + 1) / s
        ≤ Real.Gamma (s + 1) / a :=
          div_le_div_of_nonneg_left (Real.Gamma_pos_of_pos (by linarith)).le ha has
    _ ≤ (2 * (n.factorial : ℝ)) / a :=
          div_le_div_of_nonneg_right (by linarith) ha.le
    _ = (2 / a) * (n.factorial : ℝ) := by ring

/-- Entire absolute summability of the Mainardi–Wright series for all `0 < β < 1` and `R ≥ 0`. -/
private lemma summable_mainardiWright_abs_9A (β R : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hR : 0 ≤ R) :
    Summable (fun n : ℕ =>
      |(Real.Gamma (1 - β * ((n : ℝ) + 1)))⁻¹| / (n.factorial : ℝ) * R ^ n) := by
  let δ : ℝ := (1 - β) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hβ1)
  obtain ⟨B, hB⟩ := exists_nat_ge (max (1 : ℝ) ((max (2 * R) 1) ^ (δ⁻¹)))
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := le_trans (le_max_left 1 _) hB
  have hB_pow : 2 * R ≤ (B : ℝ) ^ δ := by
    have h1 : (max (2 * R) 1) ^ (δ⁻¹) ≤ (B : ℝ) := le_trans (le_max_right 1 _) hB
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) (δ⁻¹)) h1 hδ.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ.ne', Real.rpow_one] at h2
    exact le_trans (le_max_left (2 * R) 1) h2
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max ((B : ℝ) / β) ((β + 1) / δ))
  rw [← summable_nat_add_iff N₀]
  have hdom : Summable (fun m : ℕ => (2 / (Real.pi * β)) * ((1 / 2 : ℝ) ^ (m + N₀))) := by
    have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact ((summable_nat_add_iff N₀).mpr hgeom).mul_left (2 / (Real.pi * β))
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg (m + N₀).factorial))
      (pow_nonneg hR (m + N₀)))
    (fun m => ?_) hdom
  set n : ℕ := m + N₀
  have hn_ge : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_add_left N₀ m)
  let s : ℝ := β * ((n : ℝ) + 1)
  have hs_ge_β : β ≤ s := by dsimp [s]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_pos : 0 < s := lt_of_lt_of_le hβ0 hs_ge_β
  let q : ℕ := Nat.floor s + 1
  have hinv_le : |(Real.Gamma (1 - s))⁻¹| ≤ Real.Gamma s / Real.pi := by
    rw [← gamma_one_sub_inv_9A s hs_pos, abs_div, abs_mul,
      abs_of_pos (Real.Gamma_pos_of_pos hs_pos), abs_of_pos Real.pi_pos]
    have hsin1 : |Real.sin (Real.pi * s)| ≤ 1 := Real.abs_sin_le_one (Real.pi * s)
    exact div_le_div_of_nonneg_right
      (by nlinarith [Real.Gamma_pos_of_pos hs_pos]) Real.pi_pos.le
  have hΓ_le : Real.Gamma s ≤ (2 / β) * (q.factorial : ℝ) :=
    gamma_le_two_div_mul_factorial_floor_succ_9A β s hβ0 hs_ge_β
  have hq_ge_B : B ≤ q := by
    have h1 : (B : ℝ) ≤ (n : ℝ) * β := by
      have hM1 : (B : ℝ) / β ≤ (n : ℝ) := le_trans (le_max_left _ _) (le_trans hN₀ hn_ge)
      exact (div_le_iff₀ hβ0).mp hM1
    have h2 : s < (q : ℝ) := by dsimp [q]; push_cast; exact Nat.lt_floor_add_one s
    have h3 : (B : ℝ) < (q : ℝ) := by dsimp [s] at h2; linarith
    exact_mod_cast h3.le
  have hq_le_real : (q : ℝ) ≤ β * (n : ℝ) + (β + 1) := by
    have h1 : (Nat.floor s : ℝ) ≤ s := Nat.floor_le hs_pos.le
    dsimp [q]; push_cast; dsimp [s] at h1; linarith
  have hgap : δ * (n : ℝ) ≤ (n : ℝ) - (q : ℝ) := by
    have hM2 : (β + 1) / δ ≤ (n : ℝ) := le_trans (le_max_right _ _) (le_trans hN₀ hn_ge)
    have hlin : β + 1 ≤ δ * (n : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hM2
    dsimp [δ] at hlin ⊢
    linarith
  have hq_le_n : q ≤ n := by
    have : (q : ℝ) ≤ (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast this
  have hnq_real : δ * (n : ℝ) ≤ ((n - q : ℕ) : ℝ) := by
    have hnat : (n - q) + q = n := Nat.sub_add_cancel hq_le_n
    have hcast : ((n - q : ℕ) : ℝ) + (q : ℝ) = (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow_le : (2 * R) ^ n ≤ (q : ℝ) ^ (n - q) := by
    have h1 : (2 * R) ^ n ≤ ((B : ℝ) ^ δ) ^ n := pow_le_pow_left₀ (by positivity) hB_pow n
    have h2 : ((B : ℝ) ^ δ) ^ n = (B : ℝ) ^ (δ * (n : ℝ)) := by
      rw [← Real.rpow_natCast ((B : ℝ) ^ δ) n, ← Real.rpow_mul (by linarith)]
    have h3 : (B : ℝ) ^ (δ * (n : ℝ)) ≤ (B : ℝ) ^ ((n - q : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hB1 hnq_real
    have h4 : (B : ℝ) ^ ((n - q : ℕ) : ℝ) ≤ (q : ℝ) ^ (n - q) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith) (by exact_mod_cast hq_ge_B) (n - q)
    linarith
  have hfac_div : (q.factorial : ℝ) / (n.factorial : ℝ) * R ^ n ≤ (1 / 2 : ℝ) ^ n := by
    have hnat_ineq : q ^ (n - q) * q.factorial ≤ n.factorial := by
      have h := pow_mul_factorial_le_factorial_add_9A q (n - q)
      rwa [Nat.add_sub_of_le hq_le_n] at h
    have hreal_ineq : (q : ℝ) ^ (n - q) * (q.factorial : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast hnat_ineq
    have h2n : (2 * R) ^ n * (q.factorial : ℝ) ≤ (n.factorial : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg q.factorial)) hreal_ineq
    have hnpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [mul_pow] at h2n
    have hdiv : (2 : ℝ) ^ n * ((q.factorial : ℝ) / (n.factorial : ℝ) * R ^ n) ≤ 1 := by
      rw [show (2 : ℝ) ^ n * ((q.factorial : ℝ) / (n.factorial : ℝ) * R ^ n) =
          ((2 : ℝ) ^ n * R ^ n * (q.factorial : ℝ)) / (n.factorial : ℝ) by ring,
        div_le_one hnpos]
      exact h2n
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc
      (q.factorial : ℝ) / (n.factorial : ℝ) * R ^ n
          ≤ 1 / (2 : ℝ) ^ n := (le_div_iff₀' h2pos).mpr hdiv
      _ = (1 / 2 : ℝ) ^ n := by rw [div_pow, one_pow]
  have hcomb : |(Real.Gamma (1 - s))⁻¹| ≤ (2 / (Real.pi * β)) * (q.factorial : ℝ) := by
    have h1 := le_trans hinv_le (div_le_div_of_nonneg_right hΓ_le Real.pi_pos.le)
    calc
      |(Real.Gamma (1 - s))⁻¹| ≤ 2 / β * (q.factorial : ℝ) / Real.pi := h1
      _ = (2 / (Real.pi * β)) * (q.factorial : ℝ) := by ring
  have hstep1 : |(Real.Gamma (1 - s))⁻¹| / (n.factorial : ℝ) * R ^ n ≤
      (2 / (Real.pi * β)) * ((q.factorial : ℝ) / (n.factorial : ℝ) * R ^ n) := by
    have h1 := div_le_div_of_nonneg_right hcomb (Nat.cast_nonneg n.factorial)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR n)
    calc
      |(Real.Gamma (1 - s))⁻¹| / (n.factorial : ℝ) * R ^ n
          ≤ (2 / (Real.pi * β) * (q.factorial : ℝ)) / (n.factorial : ℝ) * R ^ n := h2
      _ = (2 / (Real.pi * β)) * ((q.factorial : ℝ) / (n.factorial : ℝ) * R ^ n) := by ring
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left hfac_div (by positivity))

/-- Stage 2 ray rotation from `θ₀ ∈ (0, π/2)` to `π/2` for any `β ∈ (0, 1)` and `u > 0`. -/
private lemma ray_rotation_to_pi_div_two_9A
    (β u θ₀ : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < u)
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2) :
    (∫ r in Set.Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (θ₀ : ℂ)) -
        ((r ^ β : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((θ₀ + Real.pi / 2) * β : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * (θ₀ : ℂ))) =
    ∫ r in Set.Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) -
        ((r ^ β : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((((Real.pi / 2) + Real.pi / 2) * β : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
  let H : ℝ → ℝ → ℂ := fun φ r =>
    Complex.exp (-Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
      ((r ^ β : ℝ) : ℂ) * Complex.exp (-Complex.I * (((φ + Real.pi / 2) * β : ℝ) : ℂ))) *
      Complex.exp (-Complex.I * (φ : ℂ))
  let I : ℝ → ℂ := fun φ => ∫ r in Set.Ioi (0 : ℝ), H φ r
  let s₀ : ℝ := Real.sin θ₀
  have hs₀_pos : 0 < s₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  let c₀ : ℝ := u * s₀
  have hc₀_pos : 0 < c₀ := mul_pos hu hs₀_pos
  have hnorm_H : ∀ φ ∈ Set.Icc θ₀ (Real.pi / 2), ∀ r ∈ Set.Ioi (0 : ℝ),
      ‖H φ r‖ ≤ Real.exp (-c₀ * r + r ^ β) := by
    intro φ hφ r hr
    have hr0 : 0 < r := hr
    dsimp [H]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-Complex.I * (φ : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [hre1, Real.exp_zero, mul_one]
    have hre_exp : (-Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
        ((r ^ β : ℝ) : ℂ) * Complex.exp (-Complex.I * (((φ + Real.pi / 2) * β : ℝ) : ℂ))).re =
        -(u * r * Real.sin φ) - r ^ β * Real.cos ((φ + Real.pi / 2) * β) := by
      rw [cexp_neg_I_mul_real_9A φ, cexp_neg_I_mul_real_9A ((φ + Real.pi / 2) * β)]
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre_exp]
    refine Real.exp_le_exp.mpr ?_
    have hsin_ge : s₀ ≤ Real.sin φ := by
      refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ hφ.1
      · exact ⟨by linarith [Real.pi_pos], hθ₀_lt.le⟩
      · exact ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
    have hcos_ge : (-1 : ℝ) ≤ Real.cos ((φ + Real.pi / 2) * β) :=
      Real.neg_one_le_cos ((φ + Real.pi / 2) * β)
    have hrβ : 0 ≤ r ^ β := Real.rpow_nonneg hr0.le β
    have h1 : c₀ * r ≤ u * r * Real.sin φ := by
      dsimp [c₀]
      have hmul := mul_le_mul_of_nonneg_left hsin_ge (mul_pos hu hr0).le
      linarith
    have h2 : -r ^ β ≤ r ^ β * Real.cos ((φ + Real.pi / 2) * β) := by
      have hmul := mul_le_mul_of_nonneg_left hcos_ge hrβ
      linarith
    linarith
  have hH_meas : ∀ φ : ℝ, AEStronglyMeasurable (H φ) (volume.restrict (Set.Ioi 0)) := by
    intro φ
    refine ((Complex.continuous_exp.measurable.comp ?_).mul measurable_const).aestronglyMeasurable
    exact (((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const).sub
      ((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const β)).mul measurable_const))
  have hdom0 : IntegrableOn (fun r : ℝ => Real.exp (-c₀ * r + r ^ β)) (Set.Ioi 0) volume := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_add_rpow_9A 0 c₀ β le_rfl hc₀_pos hβ0 hβ1
  -- 1. Continuity of `I` on `[θ₀, π / 2]`
  have hI_cont : ContinuousOn I (Set.Icc θ₀ (Real.pi / 2)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated
      (F := fun φ : Set.Icc θ₀ (Real.pi / 2) => H φ.1)
      (bound := fun r => Real.exp (-c₀ * r + r ^ β))
      (fun φ => hH_meas φ.1)
      (fun φ => ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => hnorm_H φ.1 φ.2 r hr)
      hdom0
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
    have hcont_φ : Continuous (fun φ : ℝ => H φ r) := by
      dsimp [H]
      refine (Complex.continuous_exp.comp ?_).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      exact (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).sub
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_id.add continuous_const).mul continuous_const)))))
    exact hcont_φ.comp continuous_subtype_val
  -- 2. `HasDerivAt I 0 φ` for all `φ ∈ (θ₀, π / 2)`
  have hI_deriv : ∀ φ ∈ Set.Ioo θ₀ (Real.pi / 2), HasDerivAt I 0 φ := by
    intro φ hφ
    let H' : ℝ → ℝ → ℂ := fun ψ r =>
      (-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) +
        Complex.I * (β : ℂ) * ((r ^ β : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * β : ℝ) : ℂ)) -
        Complex.I) * H ψ r
    have hdiff_H : ∀ (r ψ : ℝ), HasDerivAt (fun x : ℝ => H x r) (H' ψ r) ψ := by
      intro r ψ
      have hψ : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) ψ :=
        hasDerivAt_ofReal_comp_9A (hasDerivAt_id ψ)
      have he1 : HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ)))
          (Complex.exp (-Complex.I * (ψ : ℂ)) * (-Complex.I)) ψ :=
        hasDerivAt_cexp_comp_real_9A ((hψ.const_mul (-Complex.I)).congr_deriv (by ring))
      have hlin : HasDerivAt (fun x : ℝ => ((x + Real.pi / 2) * β : ℝ)) β ψ := by
        simpa using ((hasDerivAt_id ψ).add_const (Real.pi / 2)).mul_const β
      have he2 : HasDerivAt
          (fun x : ℝ => Complex.exp (-Complex.I * (((x + Real.pi / 2) * β : ℝ) : ℂ)))
          (Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * β : ℝ) : ℂ)) * (-Complex.I * (β : ℂ))) ψ :=
        hasDerivAt_cexp_comp_real_9A
          (((hasDerivAt_ofReal_comp_9A hlin).const_mul (-Complex.I)).congr_deriv (by ring))
      have harg : HasDerivAt (fun x : ℝ =>
          -Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) -
          ((r ^ β : ℝ) : ℂ) * Complex.exp (-Complex.I * (((x + Real.pi / 2) * β : ℝ) : ℂ)))
          (-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) +
            Complex.I * (β : ℂ) * ((r ^ β : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * β : ℝ) : ℂ))) ψ := by
        have h1 := he1.const_mul (-Complex.I * (u : ℂ) * (r : ℂ))
        have h2 := he2.const_mul ((r ^ β : ℝ) : ℂ)
        refine (h1.sub h2).congr_deriv ?_
        have hcancel : -Complex.I * (u : ℂ) * (r : ℂ) * (Complex.exp (-Complex.I * (ψ : ℂ)) * -Complex.I) =
            -(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) := by
          calc
            -Complex.I * (u : ℂ) * (r : ℂ) * (Complex.exp (-Complex.I * (ψ : ℂ)) * -Complex.I)
                = (Complex.I * Complex.I) * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) := by ring
            _ = (-1) * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) := by rw [Complex.I_mul_I]
            _ = -(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) := by ring
        rw [hcancel]
        ring
      have hE := hasDerivAt_cexp_comp_real_9A harg
      exact (hE.mul he1).congr_deriv (by dsimp [H', H]; ring)
    let bound : ℝ → ℝ := fun r => (u * r + β * r ^ β + 1) * Real.exp (-c₀ * r + r ^ β)
    have hbound_int : IntegrableOn bound (Set.Ioi 0) volume := by
      have h1 := (integrableOn_rpow_mul_exp_neg_mul_add_rpow_9A 1 c₀ β zero_le_one hc₀_pos hβ0 hβ1).const_mul u
      have h2 := (integrableOn_rpow_mul_exp_neg_mul_add_rpow_9A β c₀ β hβ0.le hc₀_pos hβ0 hβ1).const_mul β
      refine ((h1.add h2).add hdom0).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
      dsimp [bound]; rw [Real.rpow_one]; ring
    have hH'_meas : AEStronglyMeasurable (H' φ) (volume.restrict (Set.Ioi 0)) := by
      refine ((((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const).add
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const β))).mul
          measurable_const)).sub measurable_const).aestronglyMeasurable.mul (hH_meas φ)
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (s := Set.Ioo θ₀ (Real.pi / 2)) (isOpen_Ioo.mem_nhds hφ)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hφ) fun ψ _ => hH_meas ψ)
      (hdom0.mono' (hH_meas φ) (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
        hnorm_H φ ⟨hφ.1.le, hφ.2.le⟩ r hr))
      hH'_meas
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ψ hψ => by
        have hr0 : 0 < r := hr
        dsimp [H', bound]
        rw [norm_mul]
        have he1 : ‖Complex.exp (-Complex.I * (ψ : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp [Complex.mul_re]
        have he2 : ‖Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * β : ℝ) : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp [Complex.mul_re]
        have htri : ‖-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) +
            Complex.I * (β : ℂ) * ((r ^ β : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * β : ℝ) : ℂ)) -
            Complex.I‖ ≤ u * r + β * r ^ β + 1 := by
          calc
            ‖-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) +
                Complex.I * (β : ℂ) * ((r ^ β : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * β : ℝ) : ℂ)) -
                Complex.I‖
                ≤ ‖-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) +
                    Complex.I * (β : ℂ) * ((r ^ β : ℝ) : ℂ) *
                      Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * β : ℝ) : ℂ))‖ +
                  ‖Complex.I‖ := norm_sub_le _ _
            _ ≤ ‖-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ))‖ +
                ‖Complex.I * (β : ℂ) * ((r ^ β : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * β : ℝ) : ℂ))‖ + 1 := by
                  rw [Complex.norm_I]
                  linarith [norm_add_le
                    (-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)))
                    (Complex.I * (β : ℂ) * ((r ^ β : ℝ) : ℂ) *
                      Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * β : ℝ) : ℂ)))]
            _ = u * r + β * r ^ β + 1 := by
                  simp only [norm_mul, norm_neg, Complex.norm_I, he1, he2, Complex.norm_real,
                    Real.norm_eq_abs, abs_of_pos hu, abs_of_pos hr0, abs_of_pos hβ0,
                    abs_of_nonneg (Real.rpow_nonneg hr0.le β)]
                  ring
        exact mul_le_mul htri (hnorm_H ψ ⟨hψ.1.le, hψ.2.le⟩ r hr)
          (norm_nonneg (H ψ r)) (by positivity))
      hbound_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ψ _ => hdiff_H r ψ)
    -- Show `∫ r in (0, ∞), H' φ r = 0` via FTC on `r ↦ -I * r * H φ r`
    have hFTC_deriv : ∀ r : ℝ, 0 < r →
        HasDerivAt (fun x : ℝ => -Complex.I * (x : ℂ) * H φ x) (H' φ r) r := by
      intro r hr0
      have hr1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) r :=
        hasDerivAt_ofReal_comp_9A (hasDerivAt_id r)
      have hrβ : HasDerivAt (fun x : ℝ => ((x ^ β : ℝ) : ℂ)) ((β * r ^ (β - 1) : ℝ) : ℂ) r :=
        hasDerivAt_ofReal_comp_9A (Real.hasDerivAt_rpow_const (p := β) (Or.inl hr0.ne'))
      have harg : HasDerivAt (fun x : ℝ =>
          -Complex.I * (u : ℂ) * (x : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
          ((x ^ β : ℝ) : ℂ) * Complex.exp (-Complex.I * (((φ + Real.pi / 2) * β : ℝ) : ℂ)))
          (-Complex.I * (u : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
            ((β * r ^ (β - 1) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((φ + Real.pi / 2) * β : ℝ) : ℂ))) r := by
        have h1 : HasDerivAt (fun x : ℝ =>
            -Complex.I * (u : ℂ) * (x : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)))
            (-Complex.I * (u : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) r :=
          ((hr1.const_mul (-Complex.I * (u : ℂ))).mul_const
            (Complex.exp (-Complex.I * (φ : ℂ)))).congr_deriv (by ring)
        have h2 := hrβ.mul_const (Complex.exp (-Complex.I * (((φ + Real.pi / 2) * β : ℝ) : ℂ)))
        exact h1.sub h2
      have hH_r : HasDerivAt (fun x : ℝ => H φ x)
          ((-Complex.I * (u : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
            ((β * r ^ (β - 1) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((φ + Real.pi / 2) * β : ℝ) : ℂ))) * H φ r) r := by
        have hE := (hasDerivAt_cexp_comp_real_9A harg).mul_const (Complex.exp (-Complex.I * (φ : ℂ)))
        exact hE.congr_deriv (by dsimp [H]; ring)
      have hpre : HasDerivAt (fun x : ℝ => -Complex.I * (x : ℂ)) (-Complex.I) r :=
        (hr1.const_mul (-Complex.I)).congr_deriv (by ring)
      have hprod := hpre.mul hH_r
      refine hprod.congr_deriv ?_
      dsimp [H']
      have hreal : r * (β * r ^ (β - 1)) = β * r ^ β := by
        have h1 : r * r ^ (β - 1) = r ^ β := by
          conv_lhs => lhs; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hr0, show (1 : ℝ) + (β - 1) = β by ring]
        rw [mul_left_comm, h1]
      have hr_pow : (r : ℂ) * ((β * r ^ (β - 1) : ℝ) : ℂ) = (β : ℂ) * ((r ^ β : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hreal, Complex.ofReal_mul]
      calc
        -Complex.I * H φ r +
            -Complex.I * (r : ℂ) *
              ((-Complex.I * (u : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
                  ((β * r ^ (β - 1) : ℝ) : ℂ) *
                    Complex.exp (-Complex.I * (((φ + Real.pi / 2) * β : ℝ) : ℂ))) *
                H φ r)
            = (((Complex.I * Complex.I) * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) +
                Complex.I * ((r : ℂ) * ((β * r ^ (β - 1) : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * (((φ + Real.pi / 2) * β : ℝ) : ℂ)) -
                Complex.I) * H φ r := by ring
        _ = ((-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) +
                Complex.I * ((β : ℂ) * ((r ^ β : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * (((φ + Real.pi / 2) * β : ℝ) : ℂ)) -
                Complex.I) * H φ r := by rw [Complex.I_mul_I, hr_pow]; ring
        _ = _ := by ring
    have hzero_int : ∫ r in Set.Ioi (0 : ℝ), H' φ r = 0 := by
      have hInt_H' : IntegrableOn (H' φ) (Set.Ioi 0) volume := hparam.1
      have htend_lhs : Tendsto (fun n : ℕ => ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), H' φ r)
          atTop (nhds (∫ r in Set.Ioi (0 : ℝ), H' φ r)) := by
        have hrew : ∀ n : ℕ, ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), H' φ r =
            ∫ r in Set.Ioi (0 : ℝ),
              (Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2)).indicator (H' φ) r := by
          intro n
          have hle : ((n : ℝ) + 2)⁻¹ ≤ (n : ℝ) + 2 := by
            have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith [inv_le_one_of_one_le₀ h1]
          have hinter : Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) ∩ Set.Ioi 0 =
              Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) :=
            Set.inter_eq_left.mpr fun r hr => lt_trans (by positivity) hr.1
          rw [intervalIntegral.integral_of_le hle, integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc, hinter]
        simp_rw [hrew]
        refine tendsto_integral_of_dominated_convergence (fun r => ‖H' φ r‖)
          (fun n => hInt_H'.aestronglyMeasurable.indicator measurableSet_Ioc)
          hInt_H'.norm
          (fun n => ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => by
            by_cases h : r ∈ Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2)
            · rw [Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg (H' φ r))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
        have hr0 : 0 < r := hr
        obtain ⟨N, hN⟩ := exists_nat_gt (max r r⁻¹)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hr_lt : r < (n : ℝ) + 2 := lt_of_le_of_lt (le_max_left r r⁻¹) (by linarith)
        have hinv_lt : ((n : ℝ) + 2)⁻¹ < r := by
          rw [inv_lt_comm₀ (by positivity) hr0]
          exact lt_of_le_of_lt (le_max_right r r⁻¹) (by linarith)
        have hmem : r ∈ Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) := ⟨hinv_lt, hr_lt.le⟩
        rw [Set.indicator_of_mem hmem]
      have htend_rhs : Tendsto (fun n : ℕ => ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), H' φ r)
          atTop (nhds 0) := by
        have hftc : ∀ n : ℕ, ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), H' φ r =
            (-Complex.I * (((n : ℝ) + 2 : ℝ) : ℂ) * H φ ((n : ℝ) + 2)) -
            (-Complex.I * ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * H φ (((n : ℝ) + 2)⁻¹)) := by
          intro n
          have hle : ((n : ℝ) + 2)⁻¹ ≤ (n : ℝ) + 2 := by
            have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith [inv_le_one_of_one_le₀ h1]
          have hsub : Set.uIcc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) ⊆ Set.Ioi 0 := by
            rw [Set.uIcc_of_le hle]
            intro r hr; exact lt_of_lt_of_le (by positivity) hr.1
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun r hr => hFTC_deriv r (hsub hr))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
              (hInt_H'.mono_set (Set.Ioc_subset_Icc_self.trans (by
                rw [← Set.uIcc_of_le hle]; exact hsub))))
        simp_rw [hftc]
        have ht1 : Tendsto (fun n : ℕ =>
            -Complex.I * (((n : ℝ) + 2 : ℝ) : ℂ) * H φ ((n : ℝ) + 2)) atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          let R₀ : ℝ := max 1 ((2 / c₀) ^ ((1 - β)⁻¹))
          have hupper : Tendsto (fun n : ℕ => (8 / c₀ ^ 2) * ((n : ℝ) + 2)⁻¹) atTop (nhds 0) := by
            simpa using (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).const_mul
              (8 / c₀ ^ 2)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
            (Eventually.of_forall fun n => norm_nonneg _) ?_
          obtain ⟨N, hN⟩ := exists_nat_ge R₀
          filter_upwards [eventually_ge_atTop N] with n hn
          set r : ℝ := (n : ℝ) + 2
          have hr_ge : R₀ ≤ r := le_trans hN (by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            dsimp [r]; linarith)
          have hr0 : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hr_ge
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr0]
          have hpow_ge : 2 / c₀ ≤ r ^ (1 - β) := by
            have h1 : (2 / c₀) ^ ((1 - β)⁻¹) ≤ r := le_trans (le_max_right 1 _) hr_ge
            have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos two_pos hc₀_pos).le ((1 - β)⁻¹))
              h1 (by linarith : 0 ≤ 1 - β)
            rwa [← Real.rpow_mul (div_pos two_pos hc₀_pos).le, inv_mul_cancel₀ (by linarith),
              Real.rpow_one] at h2
          have hrβ_le : r ^ β ≤ (c₀ / 2) * r := by
            have h1 := mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg hr0.le β)
            rw [← Real.rpow_add hr0, show β + (1 - β) = 1 by ring, Real.rpow_one] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (half_pos hc₀_pos).le
            have h3 : (c₀ / 2) * (r ^ β * (2 / c₀)) = r ^ β := by
              have hcne : c₀ ≠ 0 := hc₀_pos.ne'
              field_simp
            linarith
          have hexp_le : Real.exp (-c₀ * r + r ^ β) ≤ Real.exp (-(c₀ / 2) * r) :=
            Real.exp_le_exp.mpr (by linarith)
          have hquad : Real.exp (-(c₀ / 2) * r) ≤ 2 / ((c₀ / 2) * r) ^ 2 := by
            set y : ℝ := (c₀ / 2) * r
            have hy0 : 0 < y := mul_pos (half_pos hc₀_pos) hr0
            have hsum := Real.sum_le_exp_of_nonneg hy0.le 3
            have hterm : y ^ 2 / ((2 : ℕ).factorial : ℝ) ≤ Real.exp y :=
              le_trans (Finset.single_le_sum
                (f := fun i : ℕ => y ^ i / (i.factorial : ℝ))
                (fun i _ => div_nonneg (pow_nonneg hy0.le i) (Nat.cast_nonneg i.factorial))
                (Finset.mem_range.mpr (by norm_num))) hsum
            have hinv := inv_anti₀ (div_pos (pow_pos hy0 2) (by norm_num)) hterm
            rw [inv_div, ← Real.exp_neg] at hinv
            have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
            have hneg : -(c₀ / 2) * r = -y := by dsimp [y]; ring
            simpa [h2f, hneg] using hinv
          calc
            r * ‖H φ r‖ ≤ r * Real.exp (-c₀ * r + r ^ β) :=
              mul_le_mul_of_nonneg_left (hnorm_H φ ⟨hφ.1.le, hφ.2.le⟩ r hr0) hr0.le
            _ ≤ r * Real.exp (-(c₀ / 2) * r) := mul_le_mul_of_nonneg_left hexp_le hr0.le
            _ ≤ r * (2 / ((c₀ / 2) * r) ^ 2) := mul_le_mul_of_nonneg_left hquad hr0.le
            _ = (8 / c₀ ^ 2) * r⁻¹ := by
              have hcne : c₀ ≠ 0 := hc₀_pos.ne'
              have hrne : r ≠ 0 := hr0.ne'
              field_simp
              ring
        have ht2 : Tendsto (fun n : ℕ =>
            -Complex.I * ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * H φ (((n : ℝ) + 2)⁻¹)) atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hinv : Tendsto (fun n : ℕ => Real.exp 1 * ((n : ℝ) + 2)⁻¹) atTop (nhds 0) := by
            simpa using (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).const_mul
              (Real.exp 1)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
            (fun n => norm_nonneg _) (fun n => ?_)
          set r : ℝ := ((n : ℝ) + 2)⁻¹
          have hr0 : 0 < r := by dsimp [r]; positivity
          have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr0]
          have hle_e : ‖H φ r‖ ≤ Real.exp 1 := by
            refine le_trans (hnorm_H φ ⟨hφ.1.le, hφ.2.le⟩ r hr0) (Real.exp_le_exp.mpr ?_)
            have hrβ : r ^ β ≤ 1 := Real.rpow_le_one hr0.le hr1 hβ0.le
            have hneg : -c₀ * r ≤ 0 := by
              rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hc₀_pos.le hr0.le)
            linarith
          have hmul := mul_le_mul_of_nonneg_left hle_e hr0.le
          linarith
        simpa using ht1.sub ht2
      exact tendsto_nhds_unique htend_lhs htend_rhs
    rw [← hzero_int]
    exact hparam.2
  exact (complex_eq_of_continuousOn_Icc_hasDerivAt_zero_9A hθ₀_lt hI_cont hI_deriv).symm

private lemma mainardiWright_sum_abs_9A (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (r : ℝ) :
    Summable (fun n : ℕ =>
      |(-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))|) := by
  refine (summable_mainardiWright_abs_9A β |r| hβ0 hβ1 (abs_nonneg r)).congr fun n => ?_
  have hfn : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg n.factorial)
  rw [abs_div, abs_mul, abs_pow, abs_neg, hfn,
    div_mul_eq_div_div, div_eq_mul_inv (|r| ^ n / (n.factorial : ℝ)), abs_inv]
  ring

private lemma mainardiWright_sum_9A (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (r : ℝ) :
    Summable (fun n : ℕ =>
      (-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))) :=
  Summable.of_norm (by simpa only [Real.norm_eq_abs] using mainardiWright_sum_abs_9A β hβ0 hβ1 r)

private lemma mainardiWright_continuous_9A (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Continuous (mainardiWright β) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  let R : ℝ := |r₀| + 1
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hcont_sub : Continuous (fun x : Set.Icc (-R) R => mainardiWright β x.1) := by
    unfold mainardiWright
    refine continuous_tsum
      (u := fun n : ℕ => |(Real.Gamma (1 - β * ((n : ℝ) + 1)))⁻¹| / (n.factorial : ℝ) * R ^ n)
      (fun n => ((continuous_subtype_val.neg.pow n).div_const _))
      (summable_mainardiWright_abs_9A β R hβ0 hβ1 hR0)
      (fun n x => ?_)
    have hfn : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg n.factorial)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, hfn,
      div_mul_eq_div_div, div_eq_mul_inv (|x.1| ^ n / (n.factorial : ℝ)), abs_inv]
    have hx_abs : |x.1| ≤ R := abs_le.mpr x.2
    have hpow : |x.1| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg x.1) hx_abs n
    have hmul := mul_le_mul_of_nonneg_left hpow
      (div_nonneg (abs_nonneg (Real.Gamma (1 - β * ((n : ℝ) + 1)))⁻¹) (Nat.cast_nonneg n.factorial))
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
  have hcontOn : ContinuousOn (mainardiWright β) (Set.Icc (-R) R) :=
    continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  have hmem : Set.Icc (-R) R ∈ 𝓝 r₀ := by
    refine Icc_mem_nhds ?_ ?_
    · dsimp [R]; linarith [neg_abs_le r₀]
    · dsimp [R]; linarith [le_abs_self r₀]
  exact hcontOn.continuousAt hmem

private lemma mainardiWright_pushforward_9A (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let p : ℝ → ℝ := fun u =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ β : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)))).re
    (∀ u : ℝ, 0 ≤ p u) ∧
    (∀ r : ℝ, 0 < r →
      mainardiWright β r = β⁻¹ * r ^ (-(1 / β) - 1) * p (r ^ (-(1 / β)))) ∧
    (∀ r : ℝ, 0 < r → 0 ≤ mainardiWright β r) := by
  dsimp only
  let p : ℝ → ℝ := fun u =>
    (1 / Real.pi) *
      (∫ η in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
          ((η ^ β : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)))).re
  have hMW_sum := mainardiWright_sum_9A β hβ0 hβ1
  -- Pull the unique `β`-stable subordinator (at `α = 2 * β`) and 7C
  have h2β0 : 0 < 2 * β := by linarith
  have h2β2 : 2 * β < 2 := by linarith
  obtain ⟨μ, hμ, _⟩ := exists_unique_stableSubordinatorMeasure (2 * β) h2β0 h2β2
  obtain ⟨_, hp7C_nonneg, _, hrot7C⟩ :=
    stableSubordinator_fourier_density_and_ray_rotation (2 * β) h2β0 h2β2 μ hμ
  have h2β_half : 2 * β / 2 = β := by ring
  have h2β_pi4 : Real.pi * (2 * β) / 4 = Real.pi * β / 2 := by ring
  have hp_nonneg : ∀ u : ℝ, 0 ≤ p u := by
    intro u
    have h := hp7C_nonneg u
    simpa only [p, h2β_half, h2β_pi4] using h
  -- Express `p u = β * u^(-(1 + β)) * mainardiWright β (u^(-β))` for all `u > 0`
  have hp_eq_MW : ∀ u : ℝ, 0 < u →
      p u = β * u ^ (-(1 + β)) * mainardiWright β (u ^ (-β)) := by
    intro u hu
    let θ₀ : ℝ := min (Real.pi / 4) (Real.pi / 4 * (β⁻¹ - 1))
    have hθ₀_pos : 0 < θ₀ := by
      have h1 : 0 < Real.pi / 4 := by positivity
      have h2 : 0 < β⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hβ0).mpr hβ1)
      exact lt_min h1 (mul_pos h1 h2)
    have hθ₀_lt : θ₀ < Real.pi / 2 :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
    have hangle : (θ₀ + Real.pi / 2) * (2 * β / 2) < Real.pi / 2 := by
      rw [h2β_half]
      have hle : θ₀ ≤ Real.pi / 4 * (β⁻¹ - 1) := min_le_right _ _
      have hmul : (θ₀ + Real.pi / 2) * β ≤ (Real.pi / 4 * (β⁻¹ - 1) + Real.pi / 2) * β :=
        mul_le_mul_of_nonneg_right (by linarith) hβ0.le
      have hsimp : (Real.pi / 4 * (β⁻¹ - 1) + Real.pi / 2) * β = Real.pi / 4 * (1 + β) := by
        have hβne : β ≠ 0 := hβ0.ne'
        field_simp
        ring
      rw [hsimp] at hmul
      nlinarith [Real.pi_pos]
    have hrot1 := hrot7C u θ₀ hu hθ₀_pos.le hθ₀_lt.le hangle
    rw [h2β_half, h2β_pi4] at hrot1
    have hrot2 := ray_rotation_to_pi_div_two_9A β u θ₀ hβ0 hβ1 hu hθ₀_pos hθ₀_lt
    let ζ : ℂ := Complex.exp (-Complex.I * ((Real.pi * β : ℝ) : ℂ))
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp [ζ]; rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hrot_full :
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ β : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)))) =
        ∫ r in Set.Ioi (0 : ℝ),
          ((Real.exp (-u * r) : ℝ) : ℂ) * Complex.exp (-((r ^ β : ℝ) : ℂ) * ζ) * (-Complex.I) := by
      rw [hrot1, hrot2]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      have he_pi2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
        rw [cexp_neg_I_mul_real_9A (Real.pi / 2), Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      have hangle2 : (Real.pi / 2 + Real.pi / 2) * β = Real.pi * β := by ring
      rw [he_pi2, hangle2, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      dsimp [ζ]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination (u : ℂ) * (r : ℂ) * hI2
    -- Expand `exp (-r^β * ζ)` term by term via Dominated Convergence
    let term : ℕ → ℝ → ℂ := fun k r =>
      ((Real.exp (-u * r) : ℝ) : ℂ) * ((-((r ^ β : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ)) *
        (-Complex.I)
    have hterm_int : ∀ k : ℕ, IntegrableOn (term k) (Set.Ioi 0) volume := by
      intro k
      have hbase := (integral_exp_neg_mul_rpow_9A (1 + (k : ℝ) * β) u (by positivity) hu).1
      refine (hbase.const_mul (((k.factorial : ℝ))⁻¹)).mono' ?_
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
      · dsimp [term]
        exact (((Complex.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
          ((((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const β)).neg.mul
            measurable_const).pow_const k).div_const _)).mul measurable_const).aestronglyMeasurable
      · have hr0 : 0 < r := hr
        dsimp [term]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-u * r)), norm_div, norm_pow, norm_mul,
          norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hr0.le β), hζ_norm, mul_one, Complex.norm_natCast]
        have hpow : (r ^ β) ^ k = r ^ ((1 + (k : ℝ) * β) - 1) := by
          rw [← Real.rpow_natCast (r ^ β) k, ← Real.rpow_mul hr0.le]; congr 1; ring
        rw [hpow, div_eq_mul_inv]
        ring_nf
        exact le_rfl
    have hterm_zero : (1 / Real.pi) * (∫ r in Set.Ioi (0 : ℝ), term 0 r).re = 0 := by
      have hrew : (fun r : ℝ => term 0 r) =
          fun r : ℝ => (-Complex.I) * ((Real.exp (-u * r) : ℝ) : ℂ) := by
        funext r; dsimp [term]; simp; ring
      rw [hrew, integral_const_mul, integral_complex_ofReal]
      simp [Complex.mul_re]
    have hterm_succ : ∀ n : ℕ,
        (1 / Real.pi) * (∫ r in Set.Ioi (0 : ℝ), term (n + 1) r).re =
          β * u ^ (-(1 + β)) *
            ((-(u ^ (-β))) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))) := by
      intro n
      let cC : ℂ := ((-1 : ℂ) ^ (n + 1) / (((n + 1).factorial : ℕ) : ℂ)) *
        ζ ^ (n + 1) * (-Complex.I)
      have hrew : ∀ r ∈ Set.Ioi (0 : ℝ), term (n + 1) r =
          cC * ((Real.exp (-u * r) * r ^ ((1 + ((n + 1 : ℕ) : ℝ) * β) - 1) : ℝ) : ℂ) := by
        intro r hr
        have hr0 : 0 < r := hr
        dsimp [term, cC]
        have hpow : ((r ^ β : ℝ) : ℂ) ^ (n + 1) =
            ((r ^ ((1 + ((n + 1 : ℕ) : ℝ) * β) - 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, ← Real.rpow_natCast (r ^ β) (n + 1), ← Real.rpow_mul hr0.le]
          congr 2; ring
        rw [show -((r ^ β : ℝ) : ℂ) * ζ = (-1 : ℂ) * ((r ^ β : ℝ) : ℂ) * ζ by ring,
          mul_pow, mul_pow, hpow, Complex.ofReal_mul]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, integral_complex_ofReal,
        (integral_exp_neg_mul_rpow_9A (1 + ((n + 1 : ℕ) : ℝ) * β) u (by positivity) hu).2]
      have hre_cC : cC.re = (-1 : ℝ) ^ n / (((n + 1).factorial : ℕ) : ℝ) *
          Real.sin (Real.pi * (((n + 1 : ℕ) : ℝ) * β)) := by
        dsimp [cC, ζ]
        rw [← Complex.exp_nat_mul]
        have he : Complex.exp (((n + 1 : ℕ) : ℂ) * (-Complex.I * ((Real.pi * β : ℝ) : ℂ))) =
            (Real.cos (Real.pi * (((n + 1 : ℕ) : ℝ) * β)) : ℂ) -
              (Real.sin (Real.pi * (((n + 1 : ℕ) : ℝ) * β)) : ℂ) * Complex.I := by
          rw [show ((n + 1 : ℕ) : ℂ) * (-Complex.I * ((Real.pi * β : ℝ) : ℂ)) =
                -Complex.I * ((Real.pi * (((n + 1 : ℕ) : ℝ) * β) : ℝ) : ℂ) by push_cast; ring,
            cexp_neg_I_mul_real_9A]
        rw [he]
        let pre : ℝ := (-1 : ℝ) ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)
        have hpre : ((-1 : ℂ) ^ (n + 1) / (((n + 1).factorial : ℕ) : ℂ)) = (pre : ℂ) := by
          dsimp [pre]; push_cast; rfl
        rw [hpre]
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, sub_zero, mul_one]
        dsimp [pre]
        rw [pow_succ]
        ring
      have hmul_re : (cC * ((Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) * β) *
          u ^ (-(1 + ((n + 1 : ℕ) : ℝ) * β)) : ℝ) : ℂ)).re =
          cC.re * (Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) * β) *
            u ^ (-(1 + ((n + 1 : ℕ) : ℝ) * β))) := by
        simp [Complex.mul_re]
      rw [hmul_re, hre_cC]
      have hΓ_step : Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) * β) =
          (((n + 1 : ℕ) : ℝ) * β) * Real.Gamma (((n + 1 : ℕ) : ℝ) * β) := by
        rw [add_comm, Real.Gamma_add_one (by positivity)]
      have hfac_step : (((n + 1).factorial : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have href := gamma_one_sub_inv_9A (((n + 1 : ℕ) : ℝ) * β) (by positivity)
      have harg_eq : ((n + 1 : ℕ) : ℝ) * β = β * ((n : ℝ) + 1) := by push_cast; ring
      have hupow : u ^ (-(1 + ((n + 1 : ℕ) : ℝ) * β)) =
          u ^ (-(1 + β)) * (u ^ (-β)) ^ n := by
        rw [← Real.rpow_natCast (u ^ (-β)) n, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
        congr 1; push_cast; ring
      have hcomb : (1 / Real.pi) * ((-1 : ℝ) ^ n / (((n + 1).factorial : ℕ) : ℝ) *
          Real.sin (Real.pi * (((n + 1 : ℕ) : ℝ) * β)) *
          Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) * β)) =
          β * ((-1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))) := by
        rw [hΓ_step, hfac_step]
        have hn1ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have h1 : (1 / Real.pi) * ((-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) *
            Real.sin (Real.pi * (((n + 1 : ℕ) : ℝ) * β)) *
            ((((n + 1 : ℕ) : ℝ) * β) * Real.Gamma (((n + 1 : ℕ) : ℝ) * β))) =
            β * ((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
              (Real.Gamma (((n + 1 : ℕ) : ℝ) * β) *
                Real.sin (Real.pi * (((n + 1 : ℕ) : ℝ) * β)) / Real.pi) := by
          field_simp
        rw [h1, href, harg_eq]
        rw [div_mul_eq_div_div, div_eq_mul_inv ((-1 : ℝ) ^ n / (n.factorial : ℝ))]
        ring
      have hneg_pow : (-(u ^ (-β))) ^ n = (-1 : ℝ) ^ n * (u ^ (-β)) ^ n := by
        rw [show -(u ^ (-β)) = (-1 : ℝ) * u ^ (-β) by ring, mul_pow]
      rw [hupow, hneg_pow]
      calc
        (1 / Real.pi) * ((-1 : ℝ) ^ n / (((n + 1).factorial : ℕ) : ℝ) *
            Real.sin (Real.pi * (((n + 1 : ℕ) : ℝ) * β)) *
            (Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) * β) * (u ^ (-(1 + β)) * (u ^ (-β)) ^ n)))
            = ((1 / Real.pi) * ((-1 : ℝ) ^ n / (((n + 1).factorial : ℕ) : ℝ) *
                Real.sin (Real.pi * (((n + 1 : ℕ) : ℝ) * β)) *
                Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) * β))) *
              (u ^ (-(1 + β)) * (u ^ (-β)) ^ n) := by ring
        _ = (β * ((-1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1))))) *
              (u ^ (-(1 + β)) * (u ^ (-β)) ^ n) := by rw [hcomb]
        _ = β * u ^ (-(1 + β)) *
              ((-1 : ℝ) ^ n * (u ^ (-β)) ^ n /
                ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))) := by ring
    have htend_int : Tendsto (fun N : ℕ =>
        ∫ r in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range (N + 1), term k r)
        atTop (nhds (∫ r in Set.Ioi (0 : ℝ),
          ((Real.exp (-u * r) : ℝ) : ℂ) * Complex.exp (-((r ^ β : ℝ) : ℂ) * ζ) *
            (-Complex.I))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun r => Real.exp (-u * r + r ^ β))
        (fun N => (integrable_finsetSum (Finset.range (N + 1)) fun k _ =>
          hterm_int k).aestronglyMeasurable)
        ((integrableOn_rpow_mul_exp_neg_mul_add_rpow_9A 0 u β le_rfl hu hβ0 hβ1).congr_fun
          (fun r _ => by simp) measurableSet_Ioi)
        (fun N => ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
      · have hr0 : 0 < r := hr
        have hfac : ∑ k ∈ Finset.range (N + 1), term k r =
            ((Real.exp (-u * r) : ℝ) : ℂ) *
              (∑ k ∈ Finset.range (N + 1), (-((r ^ β : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ)) *
              (-Complex.I) := by
          dsimp [term]
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac, norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-u * r))]
        have hsum_le : ‖∑ k ∈ Finset.range (N + 1),
            (-((r ^ β : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ)‖ ≤ Real.exp (r ^ β) := by
          calc
            ‖∑ k ∈ Finset.range (N + 1),
                (-((r ^ β : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ)‖
                ≤ ∑ k ∈ Finset.range (N + 1),
                  ‖(-((r ^ β : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ)‖ := norm_sum_le _ _
            _ = ∑ k ∈ Finset.range (N + 1), (r ^ β) ^ k / (k.factorial : ℝ) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real,
                    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr0.le β), hζ_norm,
                    mul_one, Complex.norm_natCast]
            _ ≤ Real.exp (r ^ β) := Real.sum_le_exp_of_nonneg (Real.rpow_nonneg hr0.le β) (N + 1)
        have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (-u * r)).le
        rwa [← Real.exp_add] at hmul
      · have hfac : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), term k r =
            ((Real.exp (-u * r) : ℝ) : ℂ) *
              (∑ k ∈ Finset.range (N + 1), (-((r ^ β : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ)) *
              (-Complex.I) := by
          intro N; dsimp [term]; rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [hfac]
        have hexp_lim : Tendsto (fun N : ℕ =>
            ∑ k ∈ Finset.range (N + 1), (-((r ^ β : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ))
            atTop (nhds (Complex.exp (-((r ^ β : ℝ) : ℂ) * ζ))) := by
          have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ)
            (-((r ^ β : ℝ) : ℂ) * ζ)).tendsto_sum_nat
          rw [← Complex.exp_eq_exp_ℂ] at h
          exact h.comp (tendsto_add_atTop_nat 1)
        exact (hexp_lim.const_mul _).mul_const _
    have htend_p : Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range N, β * u ^ (-(1 + β)) *
          ((-(u ^ (-β))) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))))
        atTop (nhds (p u)) := by
      have h1 := ((continuous_const_mul (1 / Real.pi)).comp Complex.continuous_re).continuousAt.tendsto.comp htend_int
      dsimp only [Function.comp_def] at h1
      rw [← hrot_full] at h1
      refine h1.congr fun N => ?_
      rw [integral_finsetSum (Finset.range (N + 1)) fun k _ => hterm_int k,
        Finset.sum_range_succ', Complex.add_re, mul_add, Complex.re_sum, Finset.mul_sum,
        hterm_zero, add_zero]
      exact Finset.sum_congr rfl fun n _ => hterm_succ n
    have htend_MW : Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range N, β * u ^ (-(1 + β)) *
          ((-(u ^ (-β))) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))))
        atTop (nhds (β * u ^ (-(1 + β)) * mainardiWright β (u ^ (-β)))) :=
      ((hMW_sum (u ^ (-β))).hasSum.mul_left (β * u ^ (-(1 + β)))).tendsto_sum_nat
    exact (tendsto_nhds_unique htend_p htend_MW)
  -- 2. Pushforward identity for `r > 0`
  have hpush : ∀ r : ℝ, 0 < r →
      mainardiWright β r = β⁻¹ * r ^ (-(1 / β) - 1) * p (r ^ (-(1 / β))) := by
    intro r hr
    set u : ℝ := r ^ (-(1 / β))
    have hu : 0 < u := Real.rpow_pos_of_pos hr (-(1 / β))
    have hu_negβ : u ^ (-β) = r := by
      dsimp [u]
      rw [← Real.rpow_mul hr.le,
        show -(1 / β) * (-β) = 1 by have hβne : β ≠ 0 := hβ0.ne'; field_simp,
        Real.rpow_one]
    have hu_pow : u ^ (-(1 + β)) = r ^ (1 / β + 1) := by
      dsimp [u]
      rw [← Real.rpow_mul hr.le]
      congr 1
      have hβne : β ≠ 0 := hβ0.ne'
      field_simp
    have hr_cancel : r ^ (-(1 / β) - 1) * r ^ (1 / β + 1) = 1 := by
      rw [← Real.rpow_add hr, show -(1 / β) - 1 + (1 / β + 1) = 0 by ring, Real.rpow_zero]
    rw [hp_eq_MW u hu, hu_negβ, hu_pow]
    calc
      mainardiWright β r
          = (β⁻¹ * β) * (r ^ (-(1 / β) - 1) * r ^ (1 / β + 1)) * mainardiWright β r := by
            rw [inv_mul_cancel₀ hβ0.ne', hr_cancel, one_mul, one_mul]
      _ = β⁻¹ * r ^ (-(1 / β) - 1) * (β * r ^ (1 / β + 1) * mainardiWright β r) := by ring
  -- 3. Nonnegativity of `mainardiWright β r` for `r > 0`
  have hMW_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ mainardiWright β r := by
    intro r hr
    rw [hpush r hr]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hβ0.le)
      (Real.rpow_nonneg hr.le (-(1 / β) - 1))) (hp_nonneg (r ^ (-(1 / β))))
  exact ⟨hp_nonneg, hpush, hMW_nonneg⟩

private lemma mainardiWrightRemainder_bound_9A (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      |mainardiWrightRemainder β K r| ≤ C * r ^ K := by
  let p : ℝ → ℝ := fun u =>
    (1 / Real.pi) *
      (∫ η in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
          ((η ^ β : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)))).re
  obtain ⟨hp_nonneg, hpush, hMW_nonneg⟩ := mainardiWright_pushforward_9A β hβ0 hβ1
  have hMW_sum_abs := mainardiWright_sum_abs_9A β hβ0 hβ1
  have hMW_sum := mainardiWright_sum_9A β hβ0 hβ1
  -- Global uniform upper bound on `p u`
  let cβ : ℝ := Real.cos (Real.pi * β / 2)
  have hcβ_pos : 0 < cβ :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hdom_p : IntegrableOn (fun η : ℝ => Real.exp (-cβ * η ^ β)) (Set.Ioi 0) volume :=
    integrableOn_exp_neg_rpow_9A β cβ hβ0 hcβ_pos
  let Mp : ℝ := (1 / Real.pi) * ∫ η in Set.Ioi (0 : ℝ), Real.exp (-cβ * η ^ β)
  have hMp_nonneg : 0 ≤ Mp := mul_nonneg (div_nonneg zero_le_one Real.pi_pos.le)
    (setIntegral_nonneg measurableSet_Ioi fun η _ => (Real.exp_pos (-cβ * η ^ β)).le)
  have hp_le_Mp : ∀ u : ℝ, p u ≤ Mp := by
    intro u
    dsimp [p, Mp]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one Real.pi_pos.le)
    let f : ℝ → ℂ := fun η => Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
      ((η ^ β : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)))
    have hf_norm : ∀ η ∈ Set.Ioi (0 : ℝ), ‖f η‖ = Real.exp (-cβ * η ^ β) := by
      intro η _
      dsimp [f, cβ]
      rw [Complex.norm_exp]
      congr 1
      rw [cexp_neg_I_mul_real_9A (Real.pi * β / 2)]
      simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hf_int : IntegrableOn f (Set.Ioi 0) volume := by
      refine hdom_p.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun η hη => (hf_norm η hη).le)
      exact (Complex.continuous_exp.measurable.comp
        (((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const).sub
          ((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const β)).mul
            measurable_const))).aestronglyMeasurable
    have h1 : (∫ η in Set.Ioi (0 : ℝ), f η).re ≤ ‖∫ η in Set.Ioi (0 : ℝ), f η‖ :=
      Complex.re_le_norm _
    have h2 : ‖∫ η in Set.Ioi (0 : ℝ), f η‖ ≤ ∫ η in Set.Ioi (0 : ℝ), ‖f η‖ :=
      norm_integral_le_integral_norm f
    have h3 : ∫ η in Set.Ioi (0 : ℝ), ‖f η‖ = ∫ η in Set.Ioi (0 : ℝ), Real.exp (-cβ * η ^ β) :=
      setIntegral_congr_fun measurableSet_Ioi hf_norm
    exact le_trans h1 (h3 ▸ h2)
  -- 4. Global remainder bound `|mainardiWrightRemainder β K r| ≤ C * r ^ K`
  ·
    intro K
    let a : ℕ → ℝ := fun n =>
      (-1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))
    have ha_abs_sum : Summable (fun n : ℕ => |a n|) := by
      simpa [a] using hMW_sum_abs 1
    let S_all : ℝ := ∑' n : ℕ, |a n|
    let S_fin : ℝ := ∑ n ∈ Finset.range K, |a n|
    let C : ℝ := max 1 (max S_all (β⁻¹ * Mp + S_fin))
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hS_all_le : S_all ≤ C := le_trans (le_max_left S_all _) (le_max_right 1 _)
    have hS_big_le : β⁻¹ * Mp + S_fin ≤ C := le_trans (le_max_right S_all _) (le_max_right 1 _)
    refine ⟨C, hC_pos, fun r hr => ?_⟩
    have hterm_eq : ∀ n : ℕ,
        (-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1))) = a n * r ^ n := by
      intro n
      dsimp [a]
      rw [show -r = (-1 : ℝ) * r by ring, mul_pow]
      ring
    by_cases hr1 : r ≤ 1
    · -- Small-`r` regime `0 < r ≤ 1`: factor `r^K` out of the shifted tail series
      have hrem_eq : mainardiWrightRemainder β K r =
          r ^ K * ∑' m : ℕ, a (m + K) * r ^ m := by
        unfold mainardiWrightRemainder mainardiWright
        have hsplit := (hMW_sum r).sum_add_tsum_nat_add K
        have hdiff : (∑' n : ℕ, (-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))) -
            ∑ n ∈ Finset.range K, (-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1))) =
            ∑' m : ℕ, (-r) ^ (m + K) / (((m + K).factorial : ℝ) * Real.Gamma (1 - β * (((m + K : ℕ) : ℝ) + 1))) := by
          linarith
        rw [hdiff, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [hterm_eq (m + K), pow_add]
        ring
      have htail_abs_sum : Summable (fun m : ℕ => |a (m + K) * r ^ m|) := by
        have hshift := (summable_nat_add_iff K).mpr ha_abs_sum
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) hshift
        rw [abs_mul, abs_pow, abs_of_pos hr]
        have hrm1 : r ^ m ≤ 1 := pow_le_one₀ hr.le hr1
        simpa using mul_le_mul_of_nonneg_left hrm1 (abs_nonneg (a (m + K)))
      have htail_le : |∑' m : ℕ, a (m + K) * r ^ m| ≤ S_all := by
        have h1 : |∑' m : ℕ, a (m + K) * r ^ m| ≤ ∑' m : ℕ, |a (m + K) * r ^ m| := by
          simpa only [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (f := fun m : ℕ => a (m + K) * r ^ m)
              (by simpa only [Real.norm_eq_abs] using htail_abs_sum)
        have hshift := (summable_nat_add_iff K).mpr ha_abs_sum
        have h2 : ∑' m : ℕ, |a (m + K) * r ^ m| ≤ ∑' m : ℕ, |a (m + K)| := by
          refine hasSum_le (fun m => ?_) htail_abs_sum.hasSum hshift.hasSum
          rw [abs_mul, abs_pow, abs_of_pos hr]
          have hrm1 : r ^ m ≤ 1 := pow_le_one₀ hr.le hr1
          simpa using mul_le_mul_of_nonneg_left hrm1 (abs_nonneg (a (m + K)))
        have h3 : ∑' m : ℕ, |a (m + K)| ≤ S_all := by
          have hs := ha_abs_sum.sum_add_tsum_nat_add K
          have hfin0 : 0 ≤ ∑ n ∈ Finset.range K, |a n| :=
            Finset.sum_nonneg fun n _ => abs_nonneg (a n)
          dsimp [S_all]
          linarith
        exact le_trans h1 (le_trans h2 h3)
      rw [hrem_eq, abs_mul, abs_of_pos (pow_pos hr K)]
      calc
        r ^ K * |∑' m : ℕ, a (m + K) * r ^ m|
            ≤ r ^ K * S_all := mul_le_mul_of_nonneg_left htail_le (pow_nonneg hr.le K)
        _ ≤ r ^ K * C := mul_le_mul_of_nonneg_left hS_all_le (pow_nonneg hr.le K)
        _ = C * r ^ K := mul_comm _ _
    · -- Large-`r` regime `1 < r`: bound `M_β(r)` via `p ≤ Mp` and polynomial terms via `r^n ≤ r^K`
      push Not at hr1
      have hMW_le : |mainardiWright β r| ≤ (β⁻¹ * Mp) * r ^ K := by
        rw [abs_of_nonneg (hMW_nonneg r hr), hpush r hr]
        have hr_neg_le : r ^ (-(1 / β) - 1) ≤ 1 := by
          have hexp_neg : -(1 / β) - 1 ≤ 0 := by
            have : 0 < 1 / β := div_pos one_pos hβ0
            linarith
          exact Real.rpow_le_one_of_one_le_of_nonpos hr1.le hexp_neg
        have hrK_ge1 : (1 : ℝ) ≤ r ^ K := one_le_pow₀ hr1.le
        have h1 : β⁻¹ * r ^ (-(1 / β) - 1) * p (r ^ (-(1 / β))) ≤ β⁻¹ * 1 * Mp := by
          have ha : β⁻¹ * r ^ (-(1 / β) - 1) ≤ β⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hr_neg_le (inv_nonneg.mpr hβ0.le)
          exact mul_le_mul ha (hp_le_Mp (r ^ (-(1 / β))))
            (hp_nonneg (r ^ (-(1 / β)))) (by positivity)
        have h2 : β⁻¹ * Mp ≤ (β⁻¹ * Mp) * r ^ K :=
          le_mul_of_one_le_right (mul_nonneg (inv_nonneg.mpr hβ0.le) hMp_nonneg) hrK_ge1
        linarith
      have hpoly_le : |∑ n ∈ Finset.range K,
          (-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))| ≤ S_fin * r ^ K := by
        calc
          |∑ n ∈ Finset.range K,
              (-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))|
              ≤ ∑ n ∈ Finset.range K,
                |(-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.range K, |a n| * r ^ K := by
                refine Finset.sum_le_sum fun n hn => ?_
                rw [hterm_eq n, abs_mul, abs_of_pos (pow_pos hr n)]
                have hnK : n ≤ K := le_of_lt (Finset.mem_range.mp hn)
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1.le hnK) (abs_nonneg (a n))
          _ = S_fin * r ^ K := (Finset.sum_mul (Finset.range K) (fun n => |a n|) (r ^ K)).symm
      unfold mainardiWrightRemainder
      have htri := abs_sub (mainardiWright β r)
        (∑ n ∈ Finset.range K, (-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1))))
      have hstep : |mainardiWright β r - ∑ n ∈ Finset.range K,
            (-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))| ≤
          (β⁻¹ * Mp + S_fin) * r ^ K := by linarith
      exact le_trans hstep (mul_le_mul_of_nonneg_right hS_big_le (pow_nonneg hr.le K))

theorem mainardiWright_eq_subordinator_pushforward_and_bound_proof
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let p : ℝ → ℝ := fun u =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ β : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)))).re
    Continuous (mainardiWright β) ∧
    (∀ r : ℝ, 0 < r →
      mainardiWright β r = β⁻¹ * r ^ (-(1 / β) - 1) * p (r ^ (-(1 / β)))) ∧
    (∀ r : ℝ, 0 < r → 0 ≤ mainardiWright β r) ∧
    (∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      |mainardiWrightRemainder β K r| ≤ C * r ^ K) := by
  dsimp only
  obtain ⟨_, hpush, hMW_nonneg⟩ := mainardiWright_pushforward_9A β hβ0 hβ1
  exact ⟨mainardiWright_continuous_9A β hβ0 hβ1, hpush, hMW_nonneg,
    mainardiWrightRemainder_bound_9A β hβ0 hβ1⟩

end FractionalTorusHeatTrace

open MeasureTheory

theorem solution
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let p : ℝ → ℝ := fun u =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ β : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)))).re
    Continuous (FractionalTorusHeatTrace.mainardiWright β) ∧
    (∀ r : ℝ, 0 < r →
      FractionalTorusHeatTrace.mainardiWright β r =
        β⁻¹ * r ^ (-(1 / β) - 1) * p (r ^ (-(1 / β)))) ∧
    (∀ r : ℝ, 0 < r → 0 ≤ FractionalTorusHeatTrace.mainardiWright β r) ∧
    (∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      |FractionalTorusHeatTrace.mainardiWrightRemainder β K r| ≤ C * r ^ K) := by
  exact FractionalTorusHeatTrace.mainardiWright_eq_subordinator_pushforward_and_bound_proof β hβ0 hβ1