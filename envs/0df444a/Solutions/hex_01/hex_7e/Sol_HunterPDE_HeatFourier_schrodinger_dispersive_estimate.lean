-- Prove2me | solution 1 for HunterPDE.HeatFourier.schrodinger_dispersive_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-06T02:23:56.883122+00:00
-- url     : https://prove2.me/submissions/3ec56b24-a3e4-4041-80b5-3687306bbcbb

import Mathlib
import Theorems.hex_d5.hex_59.Thm_Auto_riesz_thorin
import Theorems.hex_86.hex_a8.Thm_DbarRegularity_eLpNorm_fourier_two_eq
import Definitions.hex_30.hex_0a.Def_HunterPDE_HeatFourier_SchwartzCurve

noncomputable section
open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap Laplacian ENNReal
namespace HunterPDE.HeatFourier.SchrodingerDispersiveProof
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := 𝓢(E n, ℂ)

def frequencyEval (n : ℕ) (k : E n) : S n →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ k).comp
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ (E n) ℂ).comp
      (fourierCLM ℂ (S n)))

@[simp] theorem frequencyEval_apply (n : ℕ) (k : E n) (f : S n) :
    frequencyEval n k f = (𝓕 f) k := rfl

/-- A continuous linear observation transports the stipulated Schwartz strong derivative. -/
theorem observe_derivative (n : ℕ) (L : S n →L[ℝ] ℂ) (u : ℝ → S n) (v : S n) (t : ℝ)
    (h : HasStrongDerivWithinAt u v Set.univ t) :
    HasDerivAt (fun r => L (u r)) (L v) t := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hh : Tendsto (fun h : ℝ => h⁻¹ • (u (t + h) - u t)) (𝓝[≠] 0) (𝓝 v) := by
    unfold HasStrongDerivWithinAt at h
    have hs : {h : ℝ | h ≠ 0 ∧ t + h ∈ Set.univ} = ({0} : Set ℝ)ᶜ := by
      ext r
      simp
    rw [hs] at h
    exact h
  have hm := (L.continuous.tendsto v).comp hh
  simpa only [Function.comp_def, map_smul, map_sub] using hm

/-- The genuine Schwartz Laplacian transforms to its real quadratic frequency multiplier. -/
theorem fourier_laplacian (n : ℕ) (f : S n) (k : E n) :
    (𝓕 (Δ f)) k = -(((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ) * (𝓕 f) k := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM]
  simp only [fourier_smul, smul_apply,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul]
  ring

/-- An imaginary scalar generator preserves the modulus for every real time. -/
theorem scalar_norm_conserved (a : ℝ) (v : ℝ → ℂ)
    (hv : ∀ t, HasDerivAt v (-(Complex.I * (a : ℂ)) * v t) t) (t : ℝ) :
    ‖v t‖ = ‖v 0‖ := by
  have hp (t : ℝ) : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (a : ℂ) * r))
      (Complex.exp (Complex.I * (a : ℂ) * t) * (Complex.I * (a : ℂ))) t := by
    simpa only [mul_one, id_eq] using!
      (((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * (a : ℂ))).cexp).comp_ofReal
  have hd (t : ℝ) : HasDerivAt
      (fun r : ℝ => Complex.exp (Complex.I * (a : ℂ) * r) * v r) 0 t := by
    convert! (hp t).fun_mul (hv t) using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  have hn := congrArg norm hc
  simpa [norm_mul, Complex.norm_exp, Complex.mul_re] using hn

/-- Fourier observations of the actual PDE satisfy a scalar skew-Hermitian evolution. -/
theorem fourier_norm_conserved (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (t : ℝ) (k : E n) :
    ‖(𝓕 (u t)) k‖ = ‖(𝓕 f) k‖ := by
  rcases hu with ⟨hucont, hinit, ut, hut, hutcont, hpde⟩
  let a : ℝ := (2 * Real.pi) ^ 2 * ‖k‖ ^ 2
  have hode (r : ℝ) : HasDerivAt (fun r => frequencyEval n k (u r))
      (-(Complex.I * (a : ℂ)) * frequencyEval n k (u r)) r := by
    have hobs := observe_derivative n ((frequencyEval n k).restrictScalars ℝ) u (ut r) r (hut r)
    have he := congrArg (frequencyEval n k) (hpde r)
    simp only [map_smul, map_neg, smul_eq_mul, frequencyEval_apply,
      fourier_laplacian, neg_mul, neg_neg] at he
    change Complex.I * frequencyEval n k (ut r) = (a : ℂ) * frequencyEval n k (u r) at he
    have hval : frequencyEval n k (ut r) =
        -(Complex.I * (a : ℂ)) * frequencyEval n k (u r) := by
      calc
        _ = -Complex.I * (Complex.I * frequencyEval n k (ut r)) := by
          simp [← mul_assoc]
        _ = -Complex.I * ((a : ℂ) * frequencyEval n k (u r)) := by rw [he]
        _ = _ := by ring
    change HasDerivAt (fun r => frequencyEval n k (u r)) (frequencyEval n k (ut r)) r at hobs
    rw [hval] at hobs
    exact hobs
  have hn := scalar_norm_conserved a _ hode t
  simpa only [frequencyEval_apply, hinit] using hn

/-- The integrating factor yields the actual phase, rather than merely its conserved modulus. -/
theorem scalar_formula (a : ℝ) (v : ℝ → ℂ)
    (hv : ∀ t, HasDerivAt v (-(Complex.I * (a : ℂ)) * v t) t) (t : ℝ) :
    v t = Complex.exp (-(Complex.I * (a : ℂ) * t)) * v 0 := by
  have hp (r : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (a : ℂ) * s))
      (Complex.exp (Complex.I * (a : ℂ) * r) * (Complex.I * (a : ℂ))) r := by
    simpa only [mul_one, id_eq] using!
      (((hasDerivAt_id (r : ℂ)).const_mul (Complex.I * (a : ℂ))).cexp).comp_ofReal
  have hd (r : ℝ) : HasDerivAt
      (fun s : ℝ => Complex.exp (Complex.I * (a : ℂ) * s) * v s) 0 r := by
    convert! (hp r).fun_mul (hv r) using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  have hw : Complex.exp (Complex.I * (a : ℂ) * t) * v t = v 0 := by simpa using hc
  calc
    v t = (Complex.exp (-(Complex.I * (a : ℂ) * t)) *
        Complex.exp (Complex.I * (a : ℂ) * t)) * v t := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    _ = _ := by rw [mul_assoc, hw]

/-- Each frequency of a genuine strong Schwartz solution obeys the phase ODE. -/
theorem mode_ode (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (k : E n) (r : ℝ) :
    HasDerivAt (fun r => frequencyEval n k (u r))
      (-(Complex.I * (((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ)) * frequencyEval n k (u r)) r := by
  rcases hu with ⟨_, _, ut, hut, _, hpde⟩
  have hobs := observe_derivative n ((frequencyEval n k).restrictScalars ℝ) u (ut r) r (hut r)
  have he := congrArg (frequencyEval n k) (hpde r)
  simp only [map_smul, map_neg, smul_eq_mul, frequencyEval_apply,
    fourier_laplacian, neg_mul, neg_neg] at he
  change Complex.I * frequencyEval n k (ut r) =
    (((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ) * frequencyEval n k (u r) at he
  have hval : frequencyEval n k (ut r) =
      -(Complex.I * (((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ)) * frequencyEval n k (u r) := by
    calc
      _ = -Complex.I * (Complex.I * frequencyEval n k (ut r)) := by simp [← mul_assoc]
      _ = _ := by rw [he]; ring
  change HasDerivAt (fun r => frequencyEval n k (u r)) (frequencyEval n k (ut r)) r at hobs
  rw [hval] at hobs
  exact hobs

theorem fourier_formula (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (t : ℝ) (k : E n) :
    (𝓕 (u t)) k = Complex.exp (-(Complex.I * ((2 * Real.pi) ^ 2 * t : ℝ) * ‖k‖ ^ 2)) * (𝓕 f) k := by
  have h := scalar_formula ((2 * Real.pi) ^ 2 * ‖k‖ ^ 2)
    (fun r => frequencyEval n k (u r)) (mode_ode n f u hu k) t
  simp only [frequencyEval_apply, hu.2.1] at h
  have he : -(Complex.I * (((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ) * (t : ℂ)) =
      -(Complex.I * ((2 * Real.pi) ^ 2 * t : ℝ) * ‖k‖ ^ 2) := by
    push_cast
    ring
  simpa only [he] using h

theorem fourier_eLpNorm_two (n : ℕ) (g : S n) :
    eLpNorm (𝓕 g : S n) 2 volume = eLpNorm g 2 volume := by
  have h := SchwartzMap.norm_fourier_toL2_eq g
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h
  exact (ENNReal.toReal_eq_toReal_iff' ((𝓕 g).memLp 2 volume).eLpNorm_ne_top
    (g.memLp 2 volume).eLpNorm_ne_top).mp h

/-- The exact first clause of the target, strengthened to equality. -/
theorem schrodinger_L2_conserved (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (t : ℝ) :
    eLpNorm (u t) 2 volume = eLpNorm f 2 volume := by
  have h : eLpNorm (𝓕 (u t) : S n) 2 volume = eLpNorm (𝓕 f : S n) 2 volume :=
    eLpNorm_congr_norm_ae (Filter.Eventually.of_forall (fourier_norm_conserved n f u hu t))
  simpa only [fourier_eLpNorm_two] using h

/-- The real part of the reciprocal controls the regularized kernel's exponential. -/
theorem norm_gaussian_exp_le_one (z : ℂ) (hz : 0 ≤ z.re) (r : ℝ) (hr : 0 ≤ r) :
    ‖Complex.exp (-(r : ℂ) / z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.div_re, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, zero_div, add_zero]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hz) (Complex.normSq_nonneg z)

/-- Uniform control of the regularized Fresnel kernel, retaining its imaginary frequency. -/
theorem gaussian_fourier_bound (n : ℕ) (z : ℂ) (hz : 0 < z.re) (a : ℝ)
    (ha : 0 < |a|) (hza : |a| ≤ ‖z‖) (x y : E n) :
    ‖𝓕 (fun k : E n => Complex.exp (-z * ‖k‖ ^ 2 +
      2 * Real.pi * Complex.I * (inner ℝ x k : ℝ))) y‖ ≤
      (Real.pi / |a|) ^ ((n : ℝ) / 2) := by
  rw [fourier_gaussian_innerProductSpace' hz x y, norm_mul]
  have he : ‖Complex.exp (-Real.pi ^ 2 * ‖x - y‖ ^ 2 / z)‖ ≤ 1 := by
    convert norm_gaussian_exp_le_one z hz.le (Real.pi ^ 2 * ‖x - y‖ ^ 2) (by positivity) using 1
    congr 2
    push_cast
    ring
  have hp : ‖(Real.pi / z) ^ (Module.finrank ℝ (E n) / 2 : ℂ)‖ =
      (Real.pi / ‖z‖) ^ ((n : ℝ) / 2) := by
    have hr : (Module.finrank ℝ (E n) / 2 : ℂ) = (((n : ℝ) / 2) : ℂ) := by
      simp [E, finrank_euclideanSpace]
    calc
      _ = ‖(Real.pi / z) ^ (((n : ℝ) / 2 : ℝ) : ℂ)‖ := by
        congr 2
        simp [E, finrank_euclideanSpace]
      _ = _ := by
        rw [Complex.norm_cpow_real, norm_div, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]

  rw [hp]
  calc
    _ ≤ (Real.pi / ‖z‖) ^ ((n : ℝ) / 2) * 1 :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (Real.pi / |a|) ^ ((n : ℝ) / 2) := by
      rw [mul_one]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le ha hza) (by positivity)

/-- Fubini transfers the Fourier coefficient to an integrable regularized Gaussian. -/
theorem fourier_pairing (n : ℕ) (f g : E n → ℂ) (hf : Integrable f volume)
    (hg : Integrable g volume) :
    (∫ k, (𝓕 f) k * g k) = ∫ y, f y * (𝓕 g) y := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (E n))
    Real.continuous_fourierChar continuous_inner hf hg

def regPhase (n : ℕ) (a ε : ℝ) (x k : E n) : ℂ :=
  Complex.exp (-((ε : ℂ) + Complex.I * a) * ‖k‖ ^ 2 +
    2 * Real.pi * Complex.I * (inner ℝ x k : ℝ))

theorem regPhase_integrable (n : ℕ) (a ε : ℝ) (hε : 0 < ε) (x : E n) :
    Integrable (regPhase n a ε x) volume := by
  exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (by simpa using hε : 0 < ((ε : ℂ) + Complex.I * a).re)
    (2 * Real.pi * Complex.I) x

theorem regPhase_norm (n : ℕ) (a ε : ℝ) (x k : E n) :
    ‖regPhase n a ε x k‖ = Real.exp (-ε * ‖k‖ ^ 2) := by
  unfold regPhase
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, zero_add,
    one_mul, sub_zero, mul_one, add_zero, zero_sub, neg_add_rev]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
  simp

/-- The uniform bound survives removal of the positive Gaussian regularization. -/
theorem regularized_bound (n : ℕ) (f : S n) (a ε : ℝ) (ha : 0 < |a|)
    (hε : 0 < ε) (x : E n) :
    ‖∫ k, (𝓕 f) k * regPhase n a ε x k‖ ≤
      (Real.pi / |a|) ^ ((n : ℝ) / 2) * (∫ y, ‖f y‖) := by
  let C : ℝ := (Real.pi / |a|) ^ ((n : ℝ) / 2)
  have hper (y : E n) : ‖(𝓕 (regPhase n a ε x)) y‖ ≤ C := by
    apply gaussian_fourier_bound n ((ε : ℂ) + Complex.I * a)
      (by simpa using hε) a ha
    have h := Complex.abs_im_le_norm ((ε : ℂ) + Complex.I * a)
    simpa using h
  have hf : Integrable (fun y : E n => ‖f y‖ * C) volume := f.integrable.norm.mul_const C
  rw [SchwartzMap.fourier_coe, fourier_pairing n (f : E n → ℂ) _ f.integrable
    (regPhase_integrable n a ε hε x)]
  have hn : ‖∫ y : E n, f y * (𝓕 (regPhase n a ε x)) y‖ ≤ ∫ y : E n, ‖f y‖ * C := by
    apply norm_integral_le_of_norm_le hf
    filter_upwards [] with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hper y) (norm_nonneg _)
  exact hn.trans_eq (by rw [integral_mul_const]; ring)

theorem regPhase_continuous (n : ℕ) (a ε : ℝ) (x : E n) :
    Continuous (regPhase n a ε x) := by
  unfold regPhase
  fun_prop

/-- The regularized Fourier integrals converge to the given PDE solution, by dominated convergence. -/
theorem regularized_limit (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (t : ℝ) (x : E n) :
    Tendsto (fun ε : ℝ => ∫ k, (𝓕 f) k * regPhase n ((2 * Real.pi) ^ 2 * t) ε x k)
      (𝓝[>] 0) (𝓝 (u t x)) := by
  let a : ℝ := (2 * Real.pi) ^ 2 * t
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := 𝓝[>] (0 : ℝ))
    (F := fun (ε : ℝ) (k : E n) => (𝓕 f) k * regPhase n a ε x k)
    (f := fun k => (𝓕 f) k * regPhase n a 0 x k)
    (fun k : E n => ‖(𝓕 f) k‖)
    (Filter.Eventually.of_forall (fun ε =>
      ((𝓕 f).continuous.mul (regPhase_continuous n a ε x)).aestronglyMeasurable))
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [] with k
      rw [norm_mul, regPhase_norm]
      have h : Real.exp (-ε * ‖k‖ ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hε)) (sq_nonneg _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (norm_nonneg ((𝓕 f) k)))
    ((𝓕 f).integrable.norm)
    (by
      filter_upwards [] with k
      have hc : Continuous (fun ε : ℝ => (𝓕 f) k * regPhase n a ε x k) := by
        unfold regPhase
        fun_prop
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have heq (k : E n) : (𝓕 f) k * regPhase n a 0 x k =
      Real.fourierChar (inner ℝ k x) • (𝓕 (u t)) k := by
    rw [fourier_formula n f u hu t k]
    simp only [regPhase, Complex.ofReal_zero, zero_add, Circle.smul_def,
      Real.fourierChar_apply]
    have hp : 2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x k : ℝ) =
        ((2 * Real.pi * inner ℝ k x : ℝ) : ℂ) * Complex.I := by
      rw [real_inner_comm x k]
      push_cast
      ring
    rw [hp, Complex.exp_add]
    simp only [neg_mul]
    ring
  have hi : (∫ k : E n, (𝓕 f) k * regPhase n a 0 x k) = u t x := by
    simp_rw [heq]
    rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  rwa [hi] at hdom

theorem dispersive_constant (n : ℕ) (t : ℝ) :
    (Real.pi / |(2 * Real.pi) ^ 2 * t|) ^ ((n : ℝ) / 2) =
      1 / (4 * Real.pi * |t|) ^ ((n : ℝ) / 2) := by
  have h : Real.pi / |(2 * Real.pi) ^ 2 * t| = (4 * Real.pi * |t|)⁻¹ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    field_simp
    ring
  rw [h, Real.inv_rpow (by positivity), one_div]

/-- The sharp L1-to-pointwise estimate for every nonzero real time. -/
theorem schrodinger_pointwise (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (t : ℝ) (ht : t ≠ 0) (x : E n) :
    ‖u t x‖ ≤ (1 / (4 * Real.pi * |t|) ^ ((n : ℝ) / 2)) * (∫ y, ‖f y‖) := by
  have ha : 0 < |(2 * Real.pi) ^ 2 * t| := by
    apply abs_pos.mpr
    exact mul_ne_zero (pow_ne_zero _ (by positivity)) ht
  have h := le_of_tendsto (regularized_limit n f u hu t x).norm
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact regularized_bound n f ((2 * Real.pi) ^ 2 * t) ε ha hε x)
  rwa [dispersive_constant] at h

theorem point_eval_continuous (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (x : E n) :
    Continuous (fun t => u t x) := by
  exact (BoundedContinuousFunction.evalCLM ℂ x).continuous.comp
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ (E n) ℂ).continuous.comp hu.1)

theorem schrodinger_pointwise_dim_zero (f : S 0) (u : ℝ → S 0)
    (hu : IsSchwartzSchrodingerSolution f u) (t : ℝ) (x : E 0) :
    ‖u t x‖ ≤ ∫ y, ‖f y‖ := by
  by_cases ht : t = 0
  · subst t
    have hlim := ((point_eval_continuous 0 f u hu x).norm.tendsto 0).mono_left
      (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hn : r ≠ 0 := by simpa using hr
    simpa using schrodinger_pointwise 0 f u hu r hn x
  · simpa using schrodinger_pointwise 0 f u hu t ht x

/-- The sharp L1-to-Linfty endpoint, including the statement's zero-time convention. -/
theorem schrodinger_Linfty_bound (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (t : ℝ) :
    eLpNorm (u t) ∞ volume ≤
      eLpNorm f 1 volume / ENNReal.ofReal ((4 * Real.pi * |t|) ^ ((n : ℝ) / 2)) := by
  have h1 : ENNReal.ofReal (∫ y, ‖f y‖) = eLpNorm f 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_norm_eq_lintegral_enorm f.integrable]
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, div_one]
    rw [eLpNorm_exponent_top]
    have h := eLpNormEssSup_le_of_ae_bound (μ := volume) (f := u t)
      (Filter.Eventually.of_forall (fun x => schrodinger_pointwise_dim_zero f u hu t x))
    simpa only [h1] using h
  · by_cases ht : t = 0
    · subst t
      have hnp : 0 < (n : ℝ) / 2 := by exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (by norm_num)
      simp only [abs_zero, mul_zero, Real.zero_rpow hnp.ne', ENNReal.ofReal_zero]
      rw [hu.2.1]
      by_cases hf : eLpNorm f 1 volume = 0
      · have hae := (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable one_ne_zero).mp hf
        rw [eLpNorm_eq_zero_of_ae_zero hae, hf]
        simp
      · rw [ENNReal.div_zero hf]
        exact le_top
    · have hb : 0 < (4 * Real.pi * |t|) ^ ((n : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by positivity) _
      rw [eLpNorm_exponent_top]
      have h := eLpNormEssSup_le_of_ae_bound (μ := volume) (f := u t)
        (Filter.Eventually.of_forall (fun x => schrodinger_pointwise n f u hu t ht x))
      rw [ENNReal.ofReal_mul (by positivity), h1, one_div, ENNReal.ofReal_inv_of_pos hb] at h
      simpa only [div_eq_mul_inv, mul_comm] using h

/-- The first two clauses of the fetched target. -/
theorem schrodinger_endpoints (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (t : ℝ) :
    eLpNorm (u t) 2 volume ≤ eLpNorm f 2 volume ∧
      eLpNorm (u t) ∞ volume ≤ eLpNorm f 1 volume /
        ENNReal.ofReal ((4 * Real.pi * |t|) ^ ((n : ℝ) / 2)) := by
  exact ⟨(schrodinger_L2_conserved n f u hu t).le, schrodinger_Linfty_bound n f u hu t⟩

theorem fourier_continuous (n : ℕ) (f : E n → ℂ) (hf : Integrable f volume) :
    Continuous (𝓕 f) := by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf

theorem fourier_L1_bound (n : ℕ) (f : E n → ℂ) (k : E n) :
    ‖(𝓕 f) k‖ ≤ ∫ y, ‖f y‖ := by
  exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ (E n)) f k

def regOp (n : ℕ) (a ε : ℝ) (f : E n → ℂ) (x : E n) : ℂ :=
  ∫ k, (𝓕 f) k * regPhase n a ε x k

def damping (n : ℕ) (a ε : ℝ) (k : E n) : ℂ := regPhase n a ε 0 k

theorem damping_norm_le (n : ℕ) (a ε : ℝ) (hε : 0 ≤ ε) (k : E n) :
    ‖damping n a ε k‖ ≤ 1 := by
  rw [damping, regPhase_norm, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (sq_nonneg _)

theorem regOp_pairing (n : ℕ) (a ε : ℝ) (hε : 0 < ε) (f : E n → ℂ)
    (hf : Integrable f volume) (x : E n) :
    regOp n a ε f x = ∫ y, f y * (𝓕 (regPhase n a ε x)) y := by
  exact fourier_pairing n f _ hf (regPhase_integrable n a ε hε x)

theorem regOp_kernel_bound (n : ℕ) (a ε : ℝ) (ha : 0 < |a|) (hε : 0 < ε) (x y : E n) :
    ‖(𝓕 (regPhase n a ε x)) y‖ ≤ (Real.pi / |a|) ^ ((n : ℝ) / 2) := by
  apply gaussian_fourier_bound n ((ε : ℂ) + Complex.I * a)
    (by simpa using hε) a ha
  simpa using Complex.abs_im_le_norm ((ε : ℂ) + Complex.I * a)

theorem regOp_kernel_integrable (n : ℕ) (a ε : ℝ) (ha : 0 < |a|) (hε : 0 < ε)
    (f : E n → ℂ) (hf : Integrable f volume) (x : E n) :
    Integrable (fun y => f y * (𝓕 (regPhase n a ε x)) y) volume := by
  apply Integrable.mono' (hf.norm.mul_const ((Real.pi / |a|) ^ ((n : ℝ) / 2)))
    (hf.aestronglyMeasurable.mul ((fourier_continuous n _
      (regPhase_integrable n a ε hε x)).aestronglyMeasurable))
  filter_upwards [] with y
  change ‖f y * (𝓕 (regPhase n a ε x)) y‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (regOp_kernel_bound n a ε ha hε x y) (norm_nonneg _)

theorem regOp_add (n : ℕ) (a ε : ℝ) (ha : 0 < |a|) (hε : 0 < ε)
    (f g : E n → ℂ) (hf : Integrable f volume) (hg : Integrable g volume) :
    regOp n a ε (f + g) = regOp n a ε f + regOp n a ε g := by
  funext x
  simp only [Pi.add_apply]
  rw [regOp_pairing n a ε hε _ (hf.add hg), regOp_pairing n a ε hε _ hf,
    regOp_pairing n a ε hε _ hg]
  simp only [Pi.add_apply, add_mul]
  exact integral_add (regOp_kernel_integrable n a ε ha hε f hf x)
    (regOp_kernel_integrable n a ε ha hε g hg x)

theorem regOp_smul (n : ℕ) (a ε : ℝ) (hε : 0 < ε)
    (c : ℂ) (f : E n → ℂ) (hf : Integrable f volume) :
    regOp n a ε (c • f) = c • regOp n a ε f := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [regOp_pairing n a ε hε _ (hf.smul c), regOp_pairing n a ε hε _ hf]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem multiplier_integrable (n : ℕ) (a ε : ℝ) (hε : 0 < ε)
    (f : E n → ℂ) (hf : Integrable f volume) :
    Integrable (fun k => damping n a ε k * (𝓕 f) k) volume := by
  have hm : AEStronglyMeasurable (fun k => damping n a ε k * (𝓕 f) k) volume :=
    ((regPhase_continuous n a ε 0).mul (fourier_continuous n f hf)).aestronglyMeasurable
  apply Integrable.mono' ((regPhase_integrable n a ε hε 0).norm.mul_const (∫ y, ‖f y‖)) hm
  filter_upwards [] with k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (fourier_L1_bound n f k) (norm_nonneg _)

theorem regPhase_split (n : ℕ) (a ε : ℝ) (x k : E n) :
    regPhase n a ε x k = Real.fourierChar (inner ℝ k x) • damping n a ε k := by
  have hp : 2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x k : ℝ) =
      ((2 * Real.pi * inner ℝ k x : ℝ) : ℂ) * Complex.I := by
    rw [real_inner_comm x k]
    push_cast
    ring
  simp only [regPhase, damping, inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero,
    Circle.smul_def, Real.fourierChar_apply, hp, Complex.exp_add]
  ring

theorem regOp_inverse (n : ℕ) (a ε : ℝ) (f : E n → ℂ) (x : E n) :
    regOp n a ε f x = (𝓕⁻ (fun k => damping n a ε k * (𝓕 f) k)) x := by
  rw [Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards [] with k
  rw [regPhase_split]
  simp only [Circle.smul_def]
  ring

theorem regOp_continuous (n : ℕ) (a ε : ℝ) (hε : 0 < ε)
    (f : E n → ℂ) (hf : Integrable f volume) : Continuous (regOp n a ε f) := by
  have hc := (fourier_continuous n _ (multiplier_integrable n a ε hε f hf)).comp continuous_neg
  convert hc using 1
  funext x
  rw [regOp_inverse, Real.fourierInv_eq_fourier_neg]
  rfl

theorem regOp_L2 (n : ℕ) (a ε : ℝ) (hε : 0 < ε) (f : E n → ℂ)
    (hf : Integrable f volume) (hf2 : MemLp f 2 volume) :
    eLpNorm (regOp n a ε f) 2 volume ≤ eLpNorm f 2 volume := by
  let H : E n → ℂ := fun k => damping n a ε k * (𝓕 f) k
  have hH : Integrable H volume := multiplier_integrable n a ε hε f hf
  have hF2 : MemLp (𝓕 f) 2 volume :=
    ⟨(fourier_continuous n f hf).aestronglyMeasurable, by
      rw [DbarRegularity.eLpNorm_fourier_two_eq f hf hf2]; exact hf2.2⟩
  have hnorm (k : E n) : ‖H k‖ ≤ ‖(𝓕 f) k‖ := by
    dsimp [H]
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (damping_norm_le n a ε hε.le k) (norm_nonneg _)
  have hH2 : MemLp H 2 volume := hF2.mono hH.aestronglyMeasurable (Filter.Eventually.of_forall hnorm)
  calc
    eLpNorm (regOp n a ε f) 2 volume = eLpNorm ((𝓕 H) ∘ Neg.neg) 2 volume := by
      congr 1
      funext x
      rw [regOp_inverse, Real.fourierInv_eq_fourier_neg]
      rfl
    _ = eLpNorm (𝓕 H) 2 volume := eLpNorm_comp_measurePreserving
      (fourier_continuous n H hH).aestronglyMeasurable (Measure.measurePreserving_neg volume)
    _ = eLpNorm H 2 volume := DbarRegularity.eLpNorm_fourier_two_eq H hH hH2
    _ ≤ eLpNorm (𝓕 f) 2 volume := eLpNorm_mono hnorm
    _ = eLpNorm f 2 volume := DbarRegularity.eLpNorm_fourier_two_eq f hf hf2

theorem regOp_pointwise (n : ℕ) (a ε : ℝ) (ha : 0 < |a|) (hε : 0 < ε)
    (f : E n → ℂ) (hf : Integrable f volume) (x : E n) :
    ‖regOp n a ε f x‖ ≤ (Real.pi / |a|) ^ ((n : ℝ) / 2) * (∫ y, ‖f y‖) := by
  rw [regOp_pairing n a ε hε f hf x]
  have h : ‖∫ y : E n, f y * (𝓕 (regPhase n a ε x)) y‖ ≤
      ∫ y : E n, ‖f y‖ * (Real.pi / |a|) ^ ((n : ℝ) / 2) := by
    apply norm_integral_le_of_norm_le (hf.norm.mul_const ((Real.pi / |a|) ^ ((n : ℝ) / 2)))
    filter_upwards [] with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (regOp_kernel_bound n a ε ha hε x y) (norm_nonneg (f y))
  exact h.trans_eq (by rw [integral_mul_const]; ring)

theorem regOp_Linfty (n : ℕ) (a ε : ℝ) (ha : 0 < |a|) (hε : 0 < ε)
    (f : E n → ℂ) (hf : Integrable f volume) :
    eLpNorm (regOp n a ε f) ∞ volume ≤
      ENNReal.ofReal ((Real.pi / |a|) ^ ((n : ℝ) / 2)) * eLpNorm f 1 volume := by
  rw [eLpNorm_exponent_top]
  have h := eLpNormEssSup_le_of_ae_bound (μ := volume) (f := regOp n a ε f)
    (Filter.Eventually.of_forall (fun x => regOp_pointwise n a ε ha hε f hf x))
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_norm_eq_lintegral_enorm hf,
    ← eLpNorm_one_eq_lintegral_enorm] at h
  exact h

theorem interpolation_reciprocals (p : ℝ) (hp : 2 < p) :
    (2 / p ∈ Set.Ioo (0 : ℝ) 1) ∧
    (ENNReal.ofReal (p / (p - 1)))⁻¹ =
      ENNReal.ofReal (1 - 2 / p) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (2 / p) * (2 : ℝ≥0∞)⁻¹ ∧
    (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - 2 / p) * (∞ : ℝ≥0∞)⁻¹ + ENNReal.ofReal (2 / p) * (2 : ℝ≥0∞)⁻¹ := by
  have hpp : 0 < p := by linarith
  have hθ : 0 < 2 / p := div_pos (by norm_num) hpp
  have hθ1 : 2 / p < 1 := (div_lt_one hpp).mpr hp
  have hconj : 0 < p / (p - 1) := div_pos hpp (by linarith)
  have hi2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    calc
      _ = (ENNReal.ofReal (2 : ℝ))⁻¹ := by rw [ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal ((2 : ℝ)⁻¹) := (ENNReal.ofReal_inv_of_pos (by norm_num)).symm
      _ = _ := by congr 1; norm_num
  refine ⟨⟨hθ, hθ1⟩, ?_, ?_⟩
  · rw [← ENNReal.ofReal_inv_of_pos hconj, inv_one, mul_one, hi2,
      ← ENNReal.ofReal_mul hθ.le,
      ← ENNReal.ofReal_add (by linarith : 0 ≤ 1 - 2 / p) (by positivity)]
    congr 1
    field_simp; ring
  · rw [← ENNReal.ofReal_inv_of_pos hpp, ENNReal.inv_top, mul_zero, zero_add, hi2,
      ← ENNReal.ofReal_mul hθ.le]
    congr 1
    field_simp

/-- Interpolation is first applied on its registered simple-function domain. -/
theorem regOp_simple_Lp (n : ℕ) (a ε p : ℝ) (ha : 0 < |a|) (hε : 0 < ε) (hp : 2 < p)
    (f : SimpleFunc (E n) ℂ) (hf : Integrable f volume) :
    eLpNorm (regOp n a ε f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (((Real.pi / |a|) ^ ((n : ℝ) / 2)) ^ (1 - 2 / p)) *
        eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume := by
  rcases interpolation_reciprocals p hp with ⟨hθ, hrecip, hrecip'⟩
  have h := Auto.riesz_thorin
    (μ := (volume : Measure (E n))) (ν := (volume : Measure (E n)))
    (p₀ := 1) (p₁ := 2) (q₀ := ∞) (q₁ := 2)
    (p := ENNReal.ofReal (p / (p - 1))) (q := ENNReal.ofReal p)
    (θ := 2 / p) (M₀ := (Real.pi / |a|) ^ ((n : ℝ) / 2)) (M₁ := 1)
    (fun g : SimpleFunc (E n) ℂ => regOp n a ε g)
    (by norm_num) (by norm_num) le_top (by norm_num) hθ hrecip hrecip'
    (fun g h hg hh => by
      rw [SimpleFunc.coe_add]
      exact regOp_add n a ε ha hε g h hg hh)
    (fun c g hg => by
      rw [SimpleFunc.coe_smul]
      exact regOp_smul n a ε hε c g hg)
    (fun g hg => (regOp_continuous n a ε hε g hg).measurable)
    (by positivity) (by norm_num)
    (fun g hg => regOp_Linfty n a ε ha hε g hg)
    (fun g hg => by
      rw [ENNReal.ofReal_one, one_mul]
      exact regOp_L2 n a ε hε g hg
        ((SimpleFunc.memLp_iff_integrable (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mpr hg)) f hf
  have hb := h.2
  change eLpNorm (regOp n a ε f) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal ((((Real.pi / |a|) ^ ((n : ℝ) / 2)) ^ (1 - 2 / p)) * (1 : ℝ) ^ (2 / p)) *
      eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume at hb
  rw [Real.one_rpow, mul_one] at hb
  exact hb

/-- Simple approximants converge in the input norm and through the bounded integral kernel. -/
theorem regOp_schwartz_Lp (n : ℕ) (a ε p : ℝ) (ha : 0 < |a|) (hε : 0 < ε)
    (hp : 2 < p) (f : S n) :
    eLpNorm (regOp n a ε f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (((Real.pi / |a|) ^ ((n : ℝ) / 2)) ^ (1 - 2 / p)) *
        eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume := by
  let r : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  let K : ℝ≥0∞ := ENNReal.ofReal (((Real.pi / |a|) ^ ((n : ℝ) / 2)) ^ (1 - 2 / p))
  let C : ℝ := (Real.pi / |a|) ^ ((n : ℝ) / 2)
  let g (j : ℕ) : SimpleFunc (E n) ℂ :=
    SimpleFunc.approxOn (f : E n → ℂ) f.continuous.measurable (Set.range f ∪ {0}) 0 (by simp) j
  have hg1 (j : ℕ) : Integrable (g j) volume :=
    SimpleFunc.integrable_approxOn_range f.continuous.measurable f.integrable j
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hgr : 1 ≤ r := by
    dsimp [r]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ (by linarith : 0 < p - 1)).mpr (by linarith)
  have herr : Tendsto (fun j => eLpNorm ((g j : E n → ℂ) - (f : E n → ℂ)) r volume) atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm ENNReal.ofReal_ne_top
      f.continuous.measurable (f.memLp r volume).2
  have hpoint (x : E n) : Tendsto (fun j => regOp n a ε (g j) x)
      atTop (𝓝 (regOp n a ε f x)) := by
    let kernel : E n → ℂ := 𝓕 (regPhase n a ε x)
    have hkernel : Continuous kernel := fourier_continuous n _ (regPhase_integrable n a ε hε x)
    have hd := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun (j : ℕ) (y : E n) => g j y * kernel y)
      (f := fun y => f y * kernel y)
      (fun y : E n => (‖f y‖ + ‖f y‖) * C)
      (fun j => (g j).aestronglyMeasurable.mul hkernel.aestronglyMeasurable)
      ((f.integrable.norm.add f.integrable.norm).mul_const C)
      (by
        intro j
        filter_upwards [] with y
        rw [norm_mul]
        exact mul_le_mul
          (SimpleFunc.norm_approxOn_zero_le f.continuous.measurable (by simp) y j)
          (regOp_kernel_bound n a ε ha hε x y) (norm_nonneg _) (by positivity))
      (by
        filter_upwards [] with y
        have h := SimpleFunc.tendsto_approxOn f.continuous.measurable
          (show (0 : ℂ) ∈ Set.range f ∪ {0} by simp)
          (show f y ∈ closure (Set.range f ∪ {0}) from subset_closure (by simp))
        exact h.mul_const (kernel y))
    have heq : (fun j => regOp n a ε (g j) x) =
        (fun j => ∫ y, g j y * kernel y) := by
      funext j
      exact regOp_pairing n a ε hε _ (hg1 j) x
    rw [heq, regOp_pairing n a ε hε _ f.integrable x]
    exact hd
  have hfatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
    (p := ENNReal.ofReal p) (μ := volume)
    (fun j => (regOp_continuous n a ε hε (g j) (hg1 j)).aestronglyMeasurable)
    (regOp n a ε f) (Filter.Eventually.of_forall hpoint)
  have hinput (j : ℕ) : eLpNorm (g j) r volume ≤
      eLpNorm f r volume + eLpNorm ((g j : E n → ℂ) - (f : E n → ℂ)) r volume := by
    calc
      _ = eLpNorm ((f : E n → ℂ) + ((g j : E n → ℂ) - (f : E n → ℂ))) r volume := by
        congr 1
        funext y
        simp only [Pi.add_apply, Pi.sub_apply]
        abel
      _ ≤ _ := eLpNorm_add_le f.continuous.aestronglyMeasurable
        ((g j).aestronglyMeasurable.sub f.continuous.aestronglyMeasurable) hgr
  have hbound (j : ℕ) : eLpNorm (regOp n a ε (g j)) (ENNReal.ofReal p) volume ≤
      K * (eLpNorm f r volume + eLpNorm ((g j : E n → ℂ) - (f : E n → ℂ)) r volume) := by
    apply (regOp_simple_Lp n a ε p ha hε hp (g j) (hg1 j)).trans
    gcongr
    exact hinput j
  have hR : Tendsto (fun j => K * (eLpNorm f r volume +
      eLpNorm ((g j : E n → ℂ) - (f : E n → ℂ)) r volume)) atTop (𝓝 (K * eLpNorm f r volume)) := by
    have hs : Tendsto (fun _ : ℕ => eLpNorm f r volume) atTop (𝓝 (eLpNorm f r volume)) := tendsto_const_nhds
    have h := ENNReal.Tendsto.const_mul (hs.add herr)
      (Or.inr (show K ≠ ⊤ from ENNReal.ofReal_ne_top))
    simpa only [add_zero] using h
  exact hfatou.trans ((liminf_le_liminf (Filter.Eventually.of_forall hbound)).trans_eq hR.liminf_eq)

/-- Fatou passes the uniform interpolated estimate to the oscillatory PDE evolution. -/
theorem schrodinger_Lp_nonzero (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (t p : ℝ) (ht : t ≠ 0) (hp : 2 < p) :
    eLpNorm (u t) (ENNReal.ofReal p) volume ≤
      eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume /
        ENNReal.ofReal ((4 * Real.pi * |t|) ^ ((n : ℝ) * (1 / 2 - 1 / p))) := by
  let a : ℝ := (2 * Real.pi) ^ 2 * t
  let ε (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Filter.Eventually.of_forall hε⟩
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop))
  have ha : 0 < |a| := by
    dsimp [a]
    apply abs_pos.mpr
    exact mul_ne_zero (pow_ne_zero _ (by positivity)) ht
  have hpoint (x : E n) : Tendsto (fun j => regOp n a (ε j) f x) atTop (𝓝 (u t x)) := by
    have h := (regularized_limit n f u hu t x).comp hεlim
    simpa only [regOp, SchwartzMap.fourier_coe, Function.comp_def, a] using h
  have hfatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
    (p := ENNReal.ofReal p) (μ := volume)
    (fun j => (regOp_continuous n a (ε j) (hε j) f f.integrable).aestronglyMeasurable)
    (u t) (Filter.Eventually.of_forall hpoint)
  have hbound : eLpNorm (u t) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (((Real.pi / |a|) ^ ((n : ℝ) / 2)) ^ (1 - 2 / p)) *
        eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume :=
    hfatou.trans (liminf_le_of_frequently_le
      (Filter.Eventually.of_forall (fun j => regOp_schwartz_Lp n a (ε j) p ha (hε j) hp f)).frequently)
  have hC : (((Real.pi / |a|) ^ ((n : ℝ) / 2)) ^ (1 - 2 / p)) =
      1 / (4 * Real.pi * |t|) ^ ((n : ℝ) * (1 / 2 - 1 / p)) := by
    dsimp [a]
    rw [dispersive_constant n t, one_div, Real.inv_rpow (by positivity),
      ← Real.rpow_mul (by positivity)]
    have he : (n : ℝ) / 2 * (1 - 2 / p) = (n : ℝ) * (1 / 2 - 1 / p) := by ring
    rw [he]
    simp only [one_div]
  have hB : 0 < (4 * Real.pi * |t|) ^ ((n : ℝ) * (1 / 2 - 1 / p)) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [hC, one_div, ENNReal.ofReal_inv_of_pos hB] at hbound
  simpa only [div_eq_mul_inv, mul_comm] using hbound

/-- The full intermediate-exponent estimate also includes the target's degenerate cases. -/
theorem schrodinger_Lp_bound (n : ℕ) (f : S n) (u : ℝ → S n)
    (hu : IsSchwartzSchrodingerSolution f u) (t p : ℝ) (hp : 2 < p) :
    eLpNorm (u t) (ENNReal.ofReal p) volume ≤
      eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume /
        ENNReal.ofReal ((4 * Real.pi * |t|) ^ ((n : ℝ) * (1 / 2 - 1 / p))) := by
  by_cases ht : t = 0
  · subst t
    rw [hu.2.1]
    have hpp : 0 < p := by linarith
    have hrp : 0 < p / (p - 1) := div_pos hpp (by linarith)
    have hq : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hpp)
    have hr : ENNReal.ofReal (p / (p - 1)) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hrp)
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, div_one]
      rw [volume_euclideanSpace_eq_dirac, eLpNorm_dirac _ _ hq, eLpNorm_dirac _ _ hr]
    · have he : 0 < (n : ℝ) * (1 / 2 - 1 / p) := by
        have hi : 1 / p < (1 / 2 : ℝ) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hp
        exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (by linarith)
      simp only [abs_zero, mul_zero, Real.zero_rpow he.ne', ENNReal.ofReal_zero]
      by_cases hf : eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume = 0
      · have hae := (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable hr).mp hf
        rw [eLpNorm_eq_zero_of_ae_zero hae, hf]
        simp
      · rw [ENNReal.div_zero hf]
        exact le_top
  · exact schrodinger_Lp_nonzero n f u hu t p ht hp

end HunterPDE.HeatFourier.SchrodingerDispersiveProof

open HunterPDE.HeatFourier HunterPDE.HeatFourier.SchrodingerDispersiveProof
open MeasureTheory
open scoped SchwartzMap ENNReal

theorem solution (n : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (u : ℝ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hu : IsSchwartzSchrodingerSolution f u)
    (hsmooth : IsStrongSmoothOn u Set.univ) (t : ℝ) :
    eLpNorm (u t) 2 volume ≤ eLpNorm f 2 volume ∧
    eLpNorm (u t) ∞ volume ≤
      eLpNorm f 1 volume / ENNReal.ofReal ((4 * Real.pi * |t|) ^ ((n : ℝ) / 2)) ∧
    ∀ p : ℝ, 2 < p →
      eLpNorm (u t) (ENNReal.ofReal p) volume ≤
        eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume /
          ENNReal.ofReal ((4 * Real.pi * |t|) ^ ((n : ℝ) * (1 / 2 - 1 / p))) := by
  exact ⟨(schrodinger_L2_conserved n f u hu t).le,
    schrodinger_Linfty_bound n f u hu t,
    fun p hp => schrodinger_Lp_bound n f u hu t p hp⟩
