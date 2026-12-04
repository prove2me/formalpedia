-- Prove2me | solution 1 for HunterPDE.HeatFourier.heat_parabolic_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-04T02:09:39.085596+00:00
-- url     : https://prove2.me/submissions/eed952da-3906-4c8b-afd8-5b8e9cf212d1

import Mathlib
import Definitions.hex_ad.hex_f2.Def_HunterPDE_HeatFourier_FourierTransform
import Definitions.hex_30.hex_0a.Def_HunterPDE_HeatFourier_SchwartzCurve

noncomputable section
open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap Laplacian ENNReal
namespace HunterPDE.HeatFourier.ParabolicProof
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := 𝓢(E n, ℂ)
abbrev R (n : ℕ) := 𝓢(E n, ℝ)

def frequencyEval (n : ℕ) (k : E n) : S n →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ k).comp
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ (E n) ℂ).comp
      (fourierCLM ℂ (S n)))

@[simp] theorem frequencyEval_apply (n : ℕ) (k : E n) (f : S n) :
    frequencyEval n k f = (𝓕 f) k := rfl

/-- A continuous linear observation transports the stipulated Schwartz strong derivative. -/
theorem observe_derivative (n : ℕ) (L : R n →L[ℝ] ℂ) (u : ℝ → R n) (v : R n) (t : ℝ)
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

/-- Translate the book's normalization and frequency scale to Mathlib's Fourier transform. -/
theorem book_fourier_eq (n : ℕ) (f : S n) (k : E n) :
    fourierTransform n f k = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      (𝓕 f) ((1 / (2 * Real.pi) : ℝ) • k) := by
  unfold fourierTransform
  congr 1
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [real_inner_smul_right, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one]
  rw [real_inner_comm x k, mul_comm (f x)]
  congr 1
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]


/-- View a real Schwartz function as a complex Schwartz function, continuously and linearly. -/
def complexify (n : ℕ) : R n →L[ℝ] S n := SchwartzMap.postcompCLM Complex.ofRealCLM

@[simp] theorem complexify_apply (n : ℕ) (f : R n) (x : E n) :
    complexify n f x = (f x : ℂ) := rfl

open LineDeriv in
/-- Complexification commutes with the actual directional derivative. -/
theorem complexify_lineDeriv (n : ℕ) (f : R n) (m : E n) :
    ∂_{m} (complexify n f) = complexify n (∂_{m} f) := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, complexify_apply]
  change fderiv ℝ (fun y => (f y : ℂ)) x m = (fderiv ℝ (f : E n → ℝ) x m : ℂ)
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x f.differentiableAt.hasFDerivAt
  simpa only [ContinuousLinearMap.comp_apply, Function.comp_def] using!
    congrArg (fun L : E n →L[ℝ] ℂ => L m) hd.fderiv

/-- Complexification also commutes with the genuine Schwartz Laplacian. -/
theorem complexify_laplacian (n : ℕ) (f : R n) :
    complexify n (Δ f) = Δ (complexify n f) := by
  simp only [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ (E n)),
    map_sum, complexify_lineDeriv]

def realFrequencyEval (n : ℕ) (k : E n) : R n →L[ℝ] ℂ :=
  ((frequencyEval n k).restrictScalars ℝ).comp (complexify n)

@[simp] theorem realFrequencyEval_apply (n : ℕ) (k : E n) (f : R n) :
    realFrequencyEval n k f = (𝓕 (complexify n f)) k := rfl

/-- The scalar energy identity on a closed interval needs derivatives only in its interior. -/
theorem scalar_energy (a T : ℝ) (hT : 0 ≤ T) (v : ℝ → ℂ)
    (hc : ContinuousOn v (Set.Icc 0 T))
    (hv : ∀ r ∈ Set.Ioo 0 T, HasDerivAt v (-(a : ℂ) * v r) r) :
    ‖v T‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..T, a * ‖v r‖ ^ 2) = ‖v 0‖ ^ 2 := by
  let e : ℝ → ℝ := fun r => (v r).re ^ 2 + (v r).im ^ 2
  have hecont : ContinuousOn e (Set.Icc 0 T) :=
    ((Complex.continuous_re.comp_continuousOn hc).pow 2).add
      ((Complex.continuous_im.comp_continuousOn hc).pow 2)
  have heder (r : ℝ) (hr : r ∈ Set.Ioo 0 T) : HasDerivAt e (-2 * (a * e r)) r := by
    have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hv r hr)
    have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hv r hr)
    change HasDerivAt (fun r => (v r).re) (-(a : ℂ) * v r).re r at hRe
    change HasDerivAt (fun r => (v r).im) (-(a : ℂ) * v r).im r at hIm
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero] at hRe hIm
    convert! (hRe.pow 2).fun_add (hIm.pow 2) using 1; dsimp [e]; ring
  have hsq (r : ℝ) : ‖v r‖ ^ 2 = e r := by
    rw [Complex.sq_norm]
    dsimp [e, Complex.normSq]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hecont heder
    ((continuousOn_const.mul (continuousOn_const.mul hecont)).intervalIntegrable_of_Icc hT)
  rw [intervalIntegral.integral_const_mul] at hi
  simp_rw [← hsq] at hi
  linarith

/-- The modewise time-integrated dissipation bound, in the same extended-real form as hsNorm. -/
theorem scalar_dissipation (a T : ℝ) (ha : 0 ≤ a) (hT : 0 ≤ T) (v : ℝ → ℂ)
    (hc : ContinuousOn v (Set.Icc 0 T))
    (hv : ∀ r ∈ Set.Ioo 0 T, HasDerivAt v (-(a : ℂ) * v r) r) :
    (∫⁻ t in Set.Icc 0 T, ENNReal.ofReal a * ‖v t‖ₑ ^ 2) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * ‖v 0‖ₑ ^ 2 := by
  have hc' : ContinuousOn (fun t => a * ‖v t‖ ^ 2) (Set.Icc 0 T) :=
    continuousOn_const.mul (hc.norm.pow 2)
  have hint : IntegrableOn (fun t => a * ‖v t‖ ^ 2) (Set.Icc 0 T) volume := hc'.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 T)] (fun t => a * ‖v t‖ ^ 2) :=
    Filter.Eventually.of_forall (fun t => mul_nonneg ha (sq_nonneg _))
  have he := scalar_energy a T hT v hc hv
  have hb : (∫ t in Set.Icc 0 T, a * ‖v t‖ ^ 2) ≤ (1 / 2 : ℝ) * ‖v 0‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    nlinarith [sq_nonneg ‖v T‖]
  convert ENNReal.ofReal_le_ofReal hb using 1
  · rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    funext t
    simp only [ENNReal.ofReal_mul ha, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Each true PDE solution gives a dissipative Fourier ODE on the interior time interval. -/
theorem heat_mode_ode (n : ℕ) (T : ℝ) (f : R n) (u : ℝ → R n)
    (hu : IsSchwartzHeatSolution (Set.Icc 0 T) f u) (k : E n)
    (r : ℝ) (hr : r ∈ Set.Ioo 0 T) :
    HasDerivAt (fun r => realFrequencyEval n k (u r))
      (-(((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ) * realFrequencyEval n k (u r)) r := by
  rcases hu with ⟨hucont, hinit, ut, hut, hutcont, hpde⟩
  have hri : r ∈ interior (Set.Icc 0 T) := by simpa only [interior_Icc] using hr
  have hobs := observe_derivative n (realFrequencyEval n k) u (ut r) r (hut r hri)
  have he := congrArg (fun g : R n => frequencyEval n k (complexify n g)) (hpde r hri)
  simp only [complexify_laplacian, frequencyEval_apply, fourier_laplacian] at he
  change realFrequencyEval n k (ut r) = _ at he
  rw [he] at hobs
  exact hobs

open LineDeriv in
theorem fourier_directional (n : ℕ) (f : S n) (m k : E n) :
    (𝓕 (∂_{m} f)) k = ((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      ((inner ℝ k m : ℝ) : ℂ) * (𝓕 f) k := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]
  ring

open LineDeriv in
/-- The sum of squared spatial Fourier multipliers is the positive Laplacian symbol. -/
theorem gradient_fourier_sum (n : ℕ) (f : R n) (k : E n) :
    (∑ i : Fin n, ‖(𝓕 (complexify n (∂_{EuclideanSpace.single i (1 : ℝ)} f))) k‖ ^ 2) =
      ((2 * Real.pi) ^ 2 * ‖k‖ ^ 2) * ‖(𝓕 (complexify n f)) k‖ ^ 2 := by
  simp_rw [← complexify_lineDeriv, fourier_directional, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real, one_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [← EuclideanSpace.real_norm_sq_eq]
  ring

/-- The book-normalized Fourier coefficient as a continuous real-linear observation. -/
def bookEval (n : ℕ) (k : E n) : R n →L[ℝ] ℂ :=
  ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) • realFrequencyEval n ((1 / (2 * Real.pi) : ℝ) • k)

theorem bookEval_apply (n : ℕ) (k : E n) (f : R n) :
    bookEval n k f = fourierTransform n (complexify n f) k := by
  change _ * realFrequencyEval n _ f = _
  rw [book_fourier_eq, realFrequencyEval_apply]

/-- Joint continuity follows by continuous Fourier transformation and bounded-function evaluation. -/
theorem book_joint_continuous {A : Type*} [TopologicalSpace A] (n : ℕ)
    (g : A → R n) (hg : Continuous g) :
    Continuous (fun p : A × E n => bookEval n p.2 (g p.1)) := by
  have hF : Continuous (fun p : A × E n =>
      SchwartzMap.toBoundedContinuousFunctionCLM ℂ (E n) ℂ
        (𝓕 (complexify n (g p.1)))) :=
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (E n) ℂ).continuous.comp
      ((fourierCLM ℂ (S n)).continuous.comp ((complexify n).continuous.comp
        (hg.comp continuous_fst)))
  have he := hF.eval ((continuous_const : Continuous (fun _ : A × E n => (1 / (2 * Real.pi) : ℝ))).smul continuous_snd)
  exact continuous_const.mul he

def rate (n : ℕ) (k : E n) : ℝ :=
  (2 * Real.pi) ^ 2 * ‖(1 / (2 * Real.pi) : ℝ) • k‖ ^ 2

theorem rate_nonneg (n : ℕ) (k : E n) : 0 ≤ rate n k := by
  dsimp [rate]
  positivity

theorem book_mode_ode (n : ℕ) (T : ℝ) (f : R n) (u : ℝ → R n)
    (hu : IsSchwartzHeatSolution (Set.Icc 0 T) f u)
    (r : ℝ) (hr : r ∈ Set.Ioo 0 T) (k : E n) :
    HasDerivAt (fun t => bookEval n k (u t))
      (-(rate n k : ℂ) * bookEval n k (u r)) r := by
  have hd := (heat_mode_ode n T f u hu ((1 / (2 * Real.pi) : ℝ) • k) r hr).const_mul
    ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ)
  change HasDerivAt
    (fun t => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      realFrequencyEval n ((1 / (2 * Real.pi) : ℝ) • k) (u t))
    (-(((2 * Real.pi) ^ 2 * ‖(1 / (2 * Real.pi) : ℝ) • k‖ ^ 2 : ℝ) : ℂ) *
      (((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        realFrequencyEval n ((1 / (2 * Real.pi) : ℝ) • k) (u r))) r
  convert! hd using 1; ring

open LineDeriv in
theorem gradient_book_sum (n : ℕ) (f : R n) (k : E n) :
    (∑ i : Fin n, ‖bookEval n k (∂_{EuclideanSpace.single i (1 : ℝ)} f)‖ ^ 2) =
      rate n k * ‖bookEval n k f‖ ^ 2 := by
  simp only [bookEval, smul_apply, smul_eq_mul, norm_mul, mul_pow,
    realFrequencyEval_apply]
  rw [← Finset.mul_sum, gradient_fourier_sum]
  dsimp [rate]
  ring

theorem book_continuous (n : ℕ) (f : R n) : Continuous (fun k => bookEval n k f) := by
  change Continuous (fun k : E n => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
    (𝓕 (complexify n f)) ((1 / (2 * Real.pi) : ℝ) • k))
  exact continuous_const.mul ((𝓕 (complexify n f)).continuous.comp
    ((continuous_const : Continuous (fun _ : E n => (1 / (2 * Real.pi) : ℝ))).smul continuous_id))

def weight (n : ℕ) (s : ℝ) (k : E n) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖k‖ ^ 2) ^ s)

theorem weight_continuous (n : ℕ) (s : ℝ) : Continuous (weight n s) := by
  apply ENNReal.continuous_ofReal.comp
  exact (continuous_const.add (continuous_norm.pow 2)).rpow_const (fun k => Or.inl (by change 1 + ‖k‖ ^ 2 ≠ 0; positivity))

theorem hsNorm_sq (n : ℕ) (s : ℝ) (g : S n) :
    hsNorm n s g ^ 2 = ENNReal.ofReal ((2 * Real.pi) ^ n) *
      ∫⁻ k, weight n s k * ‖fourierTransform n g k‖ₑ ^ 2 := by
  unfold hsNorm weight
  simpa only [one_div, Nat.cast_ofNat] using
    ENNReal.rpow_inv_natCast_pow (by decide : (2 : ℕ) ≠ 0)
      (ENNReal.ofReal ((2 * Real.pi) ^ n) *
        ∫⁻ k, ENNReal.ofReal ((1 + ‖k‖ ^ 2) ^ s) * ‖fourierTransform n g k‖ₑ ^ 2)

open LineDeriv in
theorem gradient_book_sum_enorm (n : ℕ) (f : R n) (k : E n) :
    (∑ i : Fin n, ‖bookEval n k (∂_{EuclideanSpace.single i (1 : ℝ)} f)‖ₑ ^ 2) =
      ENNReal.ofReal (rate n k) * ‖bookEval n k f‖ₑ ^ 2 := by
  have h := congrArg ENNReal.ofReal (gradient_book_sum n f k)
  simpa only [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
    ENNReal.ofReal_mul (rate_nonneg n k), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm] using h

open LineDeriv in
theorem hsGradient_sq (n : ℕ) (s : ℝ) (f : R n) :
    (∑ i : Fin n, hsNorm n s (complexify n (∂_{EuclideanSpace.single i (1 : ℝ)} f)) ^ 2) =
      ENNReal.ofReal ((2 * Real.pi) ^ n) *
        ∫⁻ k, weight n s k * (ENNReal.ofReal (rate n k) * ‖bookEval n k f‖ₑ ^ 2) := by
  simp_rw [hsNorm_sq]
  simp_rw [← bookEval_apply]
  rw [← Finset.mul_sum, ← lintegral_finsetSum]
  · congr 1
    apply lintegral_congr
    intro k
    rw [← Finset.mul_sum, gradient_book_sum_enorm]
  · intro i _
    exact (weight_continuous n s).measurable.mul
      ((book_continuous n (∂_{EuclideanSpace.single i (1 : ℝ)} f)).enorm.measurable.pow_const (2 : ℕ))

/-- Closed-interval contraction follows from the same dissipative energy identity. -/
theorem scalar_contraction (a T : ℝ) (ha : 0 ≤ a) (_hT : 0 ≤ T) (v : ℝ → ℂ)
    (hc : ContinuousOn v (Set.Icc 0 T))
    (hv : ∀ r ∈ Set.Ioo 0 T, HasDerivAt v (-(a : ℂ) * v r) r)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ‖v t‖ ≤ ‖v 0‖ := by
  have hc' : ContinuousOn v (Set.Icc 0 t) :=
    hc.mono (Set.Icc_subset_Icc le_rfl ht.2)
  have hv' : ∀ r ∈ Set.Ioo 0 t, HasDerivAt v (-(a : ℂ) * v r) r :=
    fun r hr => hv r ⟨hr.1, hr.2.trans_le ht.2⟩
  have he := scalar_energy a t ht.1 v hc' hv'
  have hi : 0 ≤ ∫ r in (0 : ℝ)..t, a * ‖v r‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 (fun r _ => mul_nonneg ha (sq_nonneg _))
  nlinarith [norm_nonneg (v t), norm_nonneg (v 0)]

theorem heat_contraction_Icc (n : ℕ) (T : ℝ) (hT : 0 ≤ T) (f : R n) (u : ℝ → R n)
    (hu : IsSchwartzHeatSolution (Set.Icc 0 T) f u) (s t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    hsNorm n s (complexify n (u t)) ≤ hsNorm n s (complexify n f) := by
  have hn (k : E n) : ‖bookEval n k (u t)‖ ≤ ‖bookEval n k f‖ := by
    have hc := (bookEval n k).continuous.comp_continuousOn hu.1
    have h := scalar_contraction (rate n k) T (rate_nonneg n k) hT
      (fun r => bookEval n k (u r)) hc (fun r hr => book_mode_ode n T f u hu r hr k) t ht
    simpa only [hu.2.1] using h
  have he (k : E n) : ‖bookEval n k (u t)‖ₑ ≤ ‖bookEval n k f‖ₑ := by
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hn k)
  unfold hsNorm
  simp_rw [← bookEval_apply]
  gcongr with k
  exact he k

/-- Tonelli combines the exact modewise dissipation with the Sobolev frequency weight. -/
theorem heat_gradient_integral (n : ℕ) (T : ℝ) (hT : 0 ≤ T) (f : R n) (u : ℝ → R n)
    (hu : IsSchwartzHeatSolution (Set.Icc 0 T) f u) (s : ℝ) :
    (∫⁻ t in Set.Icc 0 T, ∑ i : Fin n,
      hsNorm n s (fun x => (fderiv ℝ (u t) x (EuclideanSpace.single i 1) : ℂ)) ^ 2) ≤
        ENNReal.ofReal (1 / 2 : ℝ) * hsNorm n s (complexify n f) ^ 2 := by
  let χ : ℝ → ℝ := fun t => max 0 (min T t)
  have hχcont : Continuous χ := continuous_const.max (continuous_const.min continuous_id)
  have hχmem (t : ℝ) : χ t ∈ Set.Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hχfix (t : ℝ) (ht : t ∈ Set.Icc 0 T) : χ t = t := by
    dsimp [χ]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let g : ℝ → R n := u ∘ χ
  have hg : Continuous g := hu.1.comp_continuous hχcont hχmem
  let D : ℝ → E n → ℝ≥0∞ := fun t k =>
    weight n s k * (ENNReal.ofReal (rate n k) * ‖bookEval n k (g t)‖ₑ ^ 2)
  have hrate : Continuous (rate n) := by unfold rate; fun_prop
  have hD : Measurable (Function.uncurry D) :=
    ((weight_continuous n s).comp continuous_snd).measurable.mul
      ((ENNReal.continuous_ofReal.comp (hrate.comp continuous_snd)).measurable.mul
        ((book_joint_continuous n g hg).enorm.measurable.pow_const (2 : ℕ)))
  have hmode (k : E n) : (∫⁻ t in Set.Icc 0 T,
      ENNReal.ofReal (rate n k) * ‖bookEval n k (g t)‖ₑ ^ 2) ≤
        ENNReal.ofReal (1 / 2 : ℝ) * ‖bookEval n k f‖ₑ ^ 2 := by
    have hm := scalar_dissipation (rate n k) T (rate_nonneg n k) hT
      (fun r => bookEval n k (u r)) ((bookEval n k).continuous.comp_continuousOn hu.1)
      (fun r hr => book_mode_ode n T f u hu r hr k)
    have heq : (∫⁻ t in Set.Icc 0 T,
        ENNReal.ofReal (rate n k) * ‖bookEval n k (g t)‖ₑ ^ 2) =
      ∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (rate n k) * ‖bookEval n k (u t)‖ₑ ^ 2 := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      simp only [g, Function.comp_apply, hχfix t ht]
    rw [heq]
    simpa only [hu.2.1] using hm
  have hspace : ∀ t ∈ Set.Icc 0 T,
      (∑ i : Fin n, hsNorm n s
        (fun x => (fderiv ℝ (u t) x (EuclideanSpace.single i 1) : ℂ)) ^ 2) =
      ENNReal.ofReal ((2 * Real.pi) ^ n) * ∫⁻ k, D t k := by
    intro t ht
    have heq : g t = u t := by simp only [g, Function.comp_apply, hχfix t ht]
    rw [show D t = fun k => weight n s k *
        (ENNReal.ofReal (rate n k) * ‖bookEval n k (u t)‖ₑ ^ 2) by simp only [D, heq]]
    have hd (i : Fin n) :
        (fun x : E n => (fderiv ℝ (u t) x (EuclideanSpace.single i 1) : ℂ)) =
        (complexify n (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) (u t)) : E n → ℂ) := by
      funext x
      simp only [complexify_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    simp_rw [hd]
    exact hsGradient_sq n s (u t)
  rw [setLIntegral_congr_fun measurableSet_Icc hspace,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hD.aemeasurable]
  rw [hsNorm_sq]
  simp_rw [← bookEval_apply]
  calc
    ENNReal.ofReal ((2 * Real.pi) ^ n) *
      (∫⁻ k, ∫⁻ t in Set.Icc 0 T, D t k) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ n) *
        ∫⁻ k, weight n s k * (ENNReal.ofReal (1 / 2 : ℝ) * ‖bookEval n k f‖ₑ ^ 2) := by
      gcongr with k
      dsimp only [D]
      rw [lintegral_const_mul' (weight n s k) _ (by exact ENNReal.ofReal_ne_top)]
      gcongr
      exact hmode k
    _ = ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal ((2 * Real.pi) ^ n) *
        ∫⁻ k, weight n s k * ‖bookEval n k f‖ₑ ^ 2) := by
      simp_rw [show ∀ k, weight n s k *
          (ENNReal.ofReal (1 / 2 : ℝ) * ‖bookEval n k f‖ₑ ^ 2) =
          ENNReal.ofReal (1 / 2 : ℝ) * (weight n s k * ‖bookEval n k f‖ₑ ^ 2) by
        intro k; ac_rfl]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ac_rfl

end HunterPDE.HeatFourier.ParabolicProof
open HunterPDE.HeatFourier HunterPDE.HeatFourier.ParabolicProof
open MeasureTheory
open scoped SchwartzMap ENNReal

theorem solution (n : ℕ) (T : ℝ) (hT : 0 < T)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (u : ℝ → 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hu : IsSchwartzHeatSolution (Set.Icc 0 T) f u)
    (s : ℝ) :
    (∀ t ∈ Set.Icc 0 T,
      hsNorm n s (fun x => ((u t x : ℝ) : ℂ)) ≤ hsNorm n s (fun x => ((f x : ℝ) : ℂ))) ∧
    (∫⁻ t in Set.Icc 0 T, ∑ i : Fin n,
        hsNorm n s (fun x => ((fderiv ℝ (u t) x (EuclideanSpace.single i 1) : ℝ) : ℂ)) ^ 2)
          ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (1 / Real.sqrt 2) * hsNorm n s (fun x => ((f x : ℝ) : ℂ)) := by
  constructor
  · intro t ht
    exact heat_contraction_Icc n T hT.le f u hu s t ht
  · have h := heat_gradient_integral n T hT.le f u hu s
    have hr := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hr
    have hc : ENNReal.ofReal (1 / 2 : ℝ) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (1 / Real.sqrt 2) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
        ← Real.sqrt_eq_rpow]
      congr 1
      simp only [one_div, Real.sqrt_inv]
    have hp : (hsNorm n s (complexify n f) ^ 2) ^ (1 / 2 : ℝ) =
        hsNorm n s (complexify n f) := by
      simpa only [one_div, Nat.cast_ofNat] using
        ENNReal.pow_rpow_inv_natCast (by decide : (2 : ℕ) ≠ 0) (hsNorm n s (complexify n f))
    rw [hc, hp] at hr
    exact hr
