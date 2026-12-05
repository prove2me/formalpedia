-- Prove2me | solution 1 for HunterPDE.HeatFourier.heat_L2_Linfty_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-05T02:06:48.776472+00:00
-- url     : https://prove2.me/submissions/392e6efc-eb29-4cb2-a915-3051e5747730

import Mathlib
import Definitions.hex_30.hex_0a.Def_HunterPDE_HeatFourier_SchwartzCurve

noncomputable section
open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap Laplacian ENNReal
namespace HunterPDE.HeatFourier.HeatEstimatesProof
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

/-- Dissipative scalar modes contract, using only continuity at the initial time. -/
theorem scalar_norm_contraction (a : ℝ) (ha : 0 ≤ a) (v : ℝ → ℂ)
    (hc : ContinuousOn v (Set.Ici 0))
    (hv : ∀ r : ℝ, 0 < r → HasDerivAt v (-(a : ℂ) * v r) r)
    (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ ‖v 0‖ := by
  let e : ℝ → ℝ := fun r => (v r).re ^ 2 + (v r).im ^ 2
  have hecont : ContinuousOn e (Set.Ici 0) :=
    ((Complex.continuous_re.comp_continuousOn hc).pow 2).add
      ((Complex.continuous_im.comp_continuousOn hc).pow 2)
  have heder (r : ℝ) (hr : 0 < r) : HasDerivAt e (-2 * a * e r) r := by
    have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hv r hr)
    have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hv r hr)
    change HasDerivAt (fun r => (v r).re) (-(a : ℂ) * v r).re r at hRe
    change HasDerivAt (fun r => (v r).im) (-(a : ℂ) * v r).im r at hIm
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero] at hRe hIm
    convert! (hRe.pow 2).fun_add (hIm.pow 2) using 1; dsimp [e]; ring
  have hepos (r : ℝ) : 0 ≤ e r := by dsimp [e]; positivity
  have heanti : AntitoneOn e (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hecont
    · intro r hr
      exact (heder r (by simpa only [interior_Ici, Set.mem_Ioi] using hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(heder r (by simpa only [interior_Ici, Set.mem_Ioi] using hr)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (hepos r)
  have hb := heanti (show (0 : ℝ) ∈ Set.Ici 0 by simp) ht ht
  have hsq (r : ℝ) : ‖v r‖ ^ 2 = e r := by
    rw [Complex.sq_norm]
    dsimp [e, Complex.normSq]
    ring
  rw [← hsq t, ← hsq 0] at hb
  nlinarith [norm_nonneg (v t), norm_nonneg (v 0)]

/-- The heat PDE yields a nonpositive real generator for every Fourier observation. -/
theorem heat_fourier_norm_le (n : ℕ) (f : R n) (u : ℝ → R n)
    (hu : IsSchwartzHeatSolution (Set.Ici 0) f u) (t : ℝ) (ht : 0 ≤ t) (k : E n) :
    ‖(𝓕 (complexify n (u t))) k‖ ≤ ‖(𝓕 (complexify n f)) k‖ := by
  rcases hu with ⟨hucont, hinit, ut, hut, hutcont, hpde⟩
  let a : ℝ := (2 * Real.pi) ^ 2 * ‖k‖ ^ 2
  have hode (r : ℝ) (hr : 0 < r) : HasDerivAt (fun r => realFrequencyEval n k (u r))
      (-(a : ℂ) * realFrequencyEval n k (u r)) r := by
    have hobs := observe_derivative n (realFrequencyEval n k) u (ut r) r
      (hut r (by simpa only [interior_Ici, Set.mem_Ioi] using hr))
    have he := congrArg (fun g : R n => frequencyEval n k (complexify n g))
      (hpde r (by simpa only [interior_Ici, Set.mem_Ioi] using hr))
    simp only [complexify_laplacian, frequencyEval_apply, fourier_laplacian] at he
    change realFrequencyEval n k (ut r) = -(a : ℂ) * realFrequencyEval n k (u r) at he
    rw [he] at hobs
    exact hobs
  have hc : ContinuousOn (fun r => realFrequencyEval n k (u r)) (Set.Ici 0) :=
    (realFrequencyEval n k).continuous.comp_continuousOn hucont
  have hn := scalar_norm_contraction a (by dsimp [a]; positivity) _ hc hode t ht
  simpa only [realFrequencyEval_apply, hinit] using hn

/-- Solve a dissipative scalar ODE without imposing differentiability at the initial time. -/
theorem scalar_formula (a : ℝ) (v : ℝ → ℂ) (hc : ContinuousOn v (Set.Ici 0))
    (hv : ∀ r : ℝ, 0 < r → HasDerivAt v (-(a : ℂ) * v r) r)
    (t : ℝ) (ht : 0 ≤ t) : v t = (Real.exp (-a * t) : ℂ) * v 0 := by
  let w : ℝ → ℂ := fun r => (Real.exp (a * r) : ℂ) * v r
  have hwc : ContinuousOn w (Set.Icc 0 t) := by
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn).mul
        (hc.mono (fun r hr => hr.1))
  have hwd (r : ℝ) (hr : r ∈ Set.Ioo 0 t) : HasDerivAt w 0 r := by
    have he := ((hasDerivAt_id r).const_mul a).exp
    have hec := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r he
    have hd := hec.mul (hv r hr.1)
    convert! hd using 1
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, id_eq, mul_one, Function.comp_def]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hwc hwd
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 t)
  have hw : (Real.exp (a * t) : ℂ) * v t = v 0 := by
    apply sub_eq_zero.mp
    simpa [w] using hi.symm
  have he : (Real.exp (-a * t) : ℂ) * (Real.exp (a * t) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
    simp
  calc
    v t = ((Real.exp (-a * t) : ℂ) * (Real.exp (a * t) : ℂ)) * v t := by rw [he, one_mul]
    _ = (Real.exp (-a * t) : ℂ) * v 0 := by rw [mul_assoc, hw]

/-- The actual heat PDE gives the Gaussian evolution of every Fourier coefficient. -/
theorem heat_fourier_formula (n : ℕ) (f : R n) (u : ℝ → R n)
    (hu : IsSchwartzHeatSolution (Set.Ici 0) f u) (t : ℝ) (ht : 0 ≤ t) (k : E n) :
    (𝓕 (complexify n (u t))) k =
      (Real.exp (-((2 * Real.pi) ^ 2 * t) * ‖k‖ ^ 2) : ℂ) * (𝓕 (complexify n f)) k := by
  rcases hu with ⟨hucont, hinit, ut, hut, hutcont, hpde⟩
  let a : ℝ := (2 * Real.pi) ^ 2 * ‖k‖ ^ 2
  have hode (r : ℝ) (hr : 0 < r) : HasDerivAt (fun r => realFrequencyEval n k (u r))
      (-(a : ℂ) * realFrequencyEval n k (u r)) r := by
    have hri : r ∈ interior (Set.Ici 0) := by simpa only [interior_Ici, Set.mem_Ioi] using hr
    have hobs := observe_derivative n (realFrequencyEval n k) u (ut r) r (hut r hri)
    have he := congrArg (fun g : R n => frequencyEval n k (complexify n g)) (hpde r hri)
    simp only [complexify_laplacian, frequencyEval_apply, fourier_laplacian] at he
    change realFrequencyEval n k (ut r) = -(a : ℂ) * realFrequencyEval n k (u r) at he
    rw [he] at hobs
    exact hobs
  have hc : ContinuousOn (fun r => realFrequencyEval n k (u r)) (Set.Ici 0) :=
    (realFrequencyEval n k).continuous.comp_continuousOn hucont
  have h := scalar_formula a _ hc hode t ht
  simp only [realFrequencyEval_apply, hinit] at h
  convert h using 2; congr 2; dsimp [a]; ring

/-- Plancherel transfers the pointwise coefficient contraction to the actual L2 norm. -/
theorem fourier_eLpNorm_two (n : ℕ) (g : S n) :
    eLpNorm (𝓕 g : S n) 2 volume = eLpNorm g 2 volume := by
  have h := SchwartzMap.norm_fourier_toL2_eq g
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h
  have h1 := ENNReal.toReal_le_toReal ((𝓕 g).memLp 2 volume).eLpNorm_ne_top
    (g.memLp 2 volume).eLpNorm_ne_top
  exact le_antisymm (h1.mp h.le) ((ENNReal.toReal_le_toReal
    (g.memLp 2 volume).eLpNorm_ne_top ((𝓕 g).memLp 2 volume).eLpNorm_ne_top).mp h.ge)

theorem complexify_eLpNorm (n : ℕ) (p : ℝ≥0∞) (f : R n) :
    eLpNorm (complexify n f) p volume = eLpNorm f p volume := by
  apply eLpNorm_congr_norm_ae
  filter_upwards [] with x
  simp only [complexify_apply, Complex.norm_real]

theorem heat_L2_bound (n : ℕ) (f : R n) (u : ℝ → R n)
    (hu : IsSchwartzHeatSolution (Set.Ici 0) f u) (t : ℝ) (ht : 0 ≤ t) :
    eLpNorm (u t) 2 volume ≤ eLpNorm f 2 volume := by
  have h : eLpNorm (𝓕 (complexify n (u t)) : S n) 2 volume ≤
      eLpNorm (𝓕 (complexify n f) : S n) 2 volume :=
    eLpNorm_mono (fun k => heat_fourier_norm_le n f u hu t ht k)
  simpa only [fourier_eLpNorm_two, complexify_eLpNorm] using h

/-- The real Gaussian is integrable on every finite-dimensional Euclidean space. -/
theorem gaussian_integrable (n : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun k : E n => Real.exp (-b * ‖k‖ ^ 2)) volume := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (b : ℂ).re from hb) 0 (0 : E n)).norm
  convert! h using 1
  funext k
  simp only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The Gaussian frequency mass is precisely the desired heat-kernel peak constant. -/
theorem heat_gaussian_mass (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (∫ k : E n, Real.exp (-((2 * Real.pi) ^ 2 * t) * ‖k‖ ^ 2)) =
      1 / (4 * Real.pi * t) ^ ((n : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  have h : Real.pi / ((2 * Real.pi) ^ 2 * t) = (4 * Real.pi * t)⁻¹ := by
    field_simp; ring
  rw [h, Real.inv_rpow (by positivity), one_div]

/-- Fourier inversion bounds any Schwartz function by the L1 norm of its Fourier transform. -/
theorem norm_le_integral_fourier (n : ℕ) (g : S n) (x : E n) :
    ‖g x‖ ≤ ∫ k, ‖(𝓕 g) k‖ := by
  have hi := norm_integral_le_integral_norm (μ := volume)
    (fun k : E n => Real.fourierChar (inner ℝ k x) • (𝓕 g) k)
  have heq : (∫ k : E n, Real.fourierChar (inner ℝ k x) • (𝓕 g) k) = g x := by
    rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  rw [heq] at hi
  simpa using hi

theorem gaussian_mul_integrable (n : ℕ) (b C : ℝ) (hb : 0 < b) :
    Integrable (fun k : E n => Real.exp (-b * ‖k‖ ^ 2) * C) volume :=
  (gaussian_integrable n b hb).mul_const C

/-- Quantitative peak decay follows from the true mode evolution and the initial L1 norm. -/
theorem heat_pointwise_bound (n : ℕ) (f : R n) (u : ℝ → R n)
    (hu : IsSchwartzHeatSolution (Set.Ici 0) f u) (t : ℝ) (ht : 0 < t) (x : E n) :
    ‖u t x‖ ≤ (1 / (4 * Real.pi * t) ^ ((n : ℝ) / 2)) * (∫ y, ‖f y‖) := by
  let b : ℝ := (2 * Real.pi) ^ 2 * t
  let C : ℝ := ∫ y : E n, ‖f y‖
  have hb : 0 < b := by dsimp [b]; positivity
  have hfL1 : ‖(complexify n f).toLp 1‖ = C := by
    rw [SchwartzMap.norm_toLp_one]
    simp only [complexify_apply, Complex.norm_real]
    rfl
  have hmode (k : E n) : ‖(𝓕 (complexify n (u t))) k‖ =
      Real.exp (-b * ‖k‖ ^ 2) * ‖(𝓕 (complexify n f)) k‖ := by
    rw [heat_fourier_formula n f u hu t ht.le, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hft (k : E n) : ‖(𝓕 (complexify n (u t))) k‖ ≤
      Real.exp (-b * ‖k‖ ^ 2) * C := by
    rw [hmode, ← hfL1]
    exact mul_le_mul_of_nonneg_left
      (SchwartzMap.norm_fourier_apply_le_toLp_one (complexify n f) k) (Real.exp_pos _).le
  have hInt : Integrable (fun k : E n => ‖(𝓕 (complexify n (u t))) k‖) volume :=
    (SchwartzMap.integrable (μ := volume) (𝓕 (complexify n (u t)) : S n)).norm
  have hGInt : Integrable (fun k : E n => Real.exp (-b * ‖k‖ ^ 2) * C) volume :=
    gaussian_mul_integrable n b C hb
  have hi : (∫ k : E n, ‖(𝓕 (complexify n (u t))) k‖) ≤
      ∫ k : E n, Real.exp (-b * ‖k‖ ^ 2) * C :=
    integral_mono hInt hGInt hft
  calc
    ‖u t x‖ = ‖complexify n (u t) x‖ := by simp only [complexify_apply, Complex.norm_real]
    _ ≤ ∫ k, ‖(𝓕 (complexify n (u t))) k‖ := norm_le_integral_fourier n _ x
    _ ≤ ∫ k : E n, Real.exp (-b * ‖k‖ ^ 2) * C := hi
    _ = (1 / (4 * Real.pi * t) ^ ((n : ℝ) / 2)) * (∫ y, ‖f y‖) := by
      rw [integral_mul_const]
      congr 1
      exact heat_gaussian_mass n t ht

end HunterPDE.HeatFourier.HeatEstimatesProof

open HunterPDE.HeatFourier HunterPDE.HeatFourier.HeatEstimatesProof
open MeasureTheory
open scoped SchwartzMap ENNReal

theorem solution (n : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (u : ℝ → 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hu : IsSchwartzHeatSolution (Set.Ici 0) f u)
    (t : ℝ) (ht : 0 < t) :
    eLpNorm (u t) 2 volume ≤ eLpNorm f 2 volume ∧
    eLpNorm (u t) ∞ volume ≤
      ENNReal.ofReal (1 / (4 * Real.pi * t) ^ ((n : ℝ) / 2)) * eLpNorm f 1 volume := by
  constructor
  · exact heat_L2_bound n f u hu t ht.le
  · rw [eLpNorm_exponent_top]
    have h := eLpNormEssSup_le_of_ae_bound (μ := volume) (f := u t)
      (Filter.Eventually.of_forall (fun x => heat_pointwise_bound n f u hu t ht x))
    have hc : 0 ≤ 1 / (4 * Real.pi * t) ^ ((n : ℝ) / 2) := by positivity
    have h1 : ENNReal.ofReal (∫ y, ‖f y‖) = eLpNorm f 1 volume := by
      rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_norm_eq_lintegral_enorm f.integrable]
    simpa only [ENNReal.ofReal_mul hc, h1] using h
