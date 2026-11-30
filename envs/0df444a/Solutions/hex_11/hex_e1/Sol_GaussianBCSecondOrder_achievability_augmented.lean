-- Prove2me | solution 1 for GaussianBCSecondOrder.achievability_augmented
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Glitzy
-- created : 2026-11-27T18:05:56.479369+00:00
-- url     : https://prove2.me/submissions/b2853f5e-3606-4b77-846e-d48d25ef2a2e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_2d.Def_GaussianBCSecondOrder_Superposition
import Theorems.hex_c0.hex_9f.Thm_GaussianBCSecondOrder_finite_blocklength_bound
import Theorems.hex_77.hex_9b.Thm_GaussianBCSecondOrder_moments_normal_approximation
import Theorems.hex_f9.hex_4f.Thm_GaussianBCSecondOrder_gaussian_characterization

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace GaussianBCSecondOrder

namespace P5

instance (S₁ S₂ ρ : ℝ) (n : ℕ) : IsProbabilityMeasure (noiseLaw S₁ S₂ ρ n) := by
  unfold noiseLaw
  infer_instance


/-! ### The standard Gaussian distribution function -/

theorem Phi_eq_cdf (x : ℝ) : Phi x = cdf (gaussianReal 0 1) x := (cdf_eq_real _ x).symm

theorem Phi_mono : Monotone Phi := fun x y h => by
  rw [Phi_eq_cdf, Phi_eq_cdf]
  exact monotone_cdf _ h

theorem Phi_nonneg (x : ℝ) : 0 ≤ Phi x := measureReal_nonneg

theorem Phi_le_one (x : ℝ) : Phi x ≤ 1 := measureReal_le_one

theorem Phi_tendsto_atBot : Tendsto Phi atBot (𝓝 0) :=
  (tendsto_cdf_atBot (gaussianReal 0 1)).congr fun x => (Phi_eq_cdf x).symm

theorem Phi_tendsto_atTop : Tendsto Phi atTop (𝓝 1) :=
  (tendsto_cdf_atTop (gaussianReal 0 1)).congr fun x => (Phi_eq_cdf x).symm

theorem Phi_sub (x y : ℝ) (h : x ≤ y) : Phi y - Phi x = (gaussianReal 0 1).real (Ioc x y) := by
  unfold Phi
  have hu : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic h).symm
  rw [hu, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  ring

theorem gaussianPDF_le_one (t : ℝ) : gaussianPDF 0 1 t ≤ 1 := by
  rw [gaussianPDF]
  refine ENNReal.ofReal_le_one.2 ?_
  rw [gaussianPDFReal]
  have h1 : (1 : ℝ) ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := by
    rw [Real.one_le_sqrt]
    have := Real.pi_gt_three
    simp
    linarith
  have h2 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by positivity
    rw [neg_div]
    linarith
  have h4 : 0 ≤ Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := (Real.exp_pos _).le
  have h5 : 0 ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ := by positivity
  calc _ ≤ 1 * 1 := mul_le_mul h2 h3 h4 zero_le_one
    _ = 1 := one_mul 1

theorem Phi_sub_le (x y : ℝ) (h : x ≤ y) : Phi y - Phi x ≤ y - x := by
  rw [Phi_sub x y h]
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
  rw [gaussianReal_apply 0 one_ne_zero, ← Real.volume_Ioc]
  calc ∫⁻ t in Ioc x y, gaussianPDF 0 1 t ≤ ∫⁻ _ in Ioc x y, 1 :=
        lintegral_mono fun t => gaussianPDF_le_one t
    _ = volume (Ioc x y) := setLIntegral_one _

theorem Phi_abs_sub_le (x y : ℝ) : |Phi x - Phi y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 (Phi_mono h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact Phi_sub_le x y h
  · rw [abs_of_nonneg (sub_nonneg.2 (Phi_mono h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact Phi_sub_le y x h

theorem Phi_continuous : Continuous Phi := by
  have : LipschitzWith 1 Phi := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    simpa using Phi_abs_sub_le x y
  exact this.continuous

theorem gauss_Ioo_pos {x y : ℝ} (h : x < y) : 0 < (gaussianReal 0 1) (Ioo x y) := by
  rw [pos_iff_ne_zero]
  intro h0
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal)) h0
  rw [Real.volume_Ioo] at this
  simp at this
  linarith

theorem Phi_strictMono : StrictMono Phi := by
  intro x y h
  have h1 := Phi_sub x y h.le
  have h2 : 0 < (gaussianReal 0 1).real (Ioc x y) :=
    ENNReal.toReal_pos (lt_of_lt_of_le (gauss_Ioo_pos h) (measure_mono Ioo_subset_Ioc_self)).ne'
      (measure_ne_top _ _)
  linarith

theorem Phi_pos (x : ℝ) : 0 < Phi x :=
  lt_of_le_of_lt (Phi_nonneg (x - 1)) (Phi_strictMono (by linarith))

theorem Phi_lt_one (x : ℝ) : Phi x < 1 :=
  lt_of_lt_of_le (Phi_strictMono (by linarith : x < x + 1)) (Phi_le_one (x + 1))

theorem gauss_singleton (x : ℝ) : (gaussianReal 0 1) {x} = 0 :=
  gaussianReal_absolutelyContinuous 0 (one_ne_zero (α := NNReal)) Real.volume_singleton

/-- `Pr(G ≥ x) = Φ(-x)` for a standard Gaussian `G`. -/
theorem gauss_Ici (x : ℝ) : (gaussianReal 0 1).real (Ici x) = Phi (-x) := by
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h : (gaussianReal 0 1) (Iic (-x)) = (gaussianReal 0 1) (Ici x) := by
    conv_lhs => rw [← hm]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext t
    simp
  unfold Phi Measure.real
  rw [h]

theorem Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  rw [← gauss_Ici]
  have h1 : (gaussianReal 0 1) (Ici x) = (gaussianReal 0 1) (Ioi x) := by
    refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
    have hu : Ici x = {x} ∪ Ioi x := by
      ext t
      simp [le_iff_eq_or_lt]
    rw [hu]
    refine (measure_union_le _ _).trans ?_
    rw [gauss_singleton, zero_add]
  have h2 : (gaussianReal 0 1).real (Ioi x) = 1 - (gaussianReal 0 1).real (Iic x) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic]
    simp
  unfold Phi
  rw [← h2]
  unfold Measure.real
  rw [h1]

theorem Phi_PhiInv {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : Phi (PhiInv ε) = ε := by
  have h1 : ∃ a, Phi a ≤ ε :=
    ((Phi_tendsto_atBot.eventually (eventually_lt_nhds hε.1)).exists).imp fun _ h => h.le
  have h2 : ∃ b, ε ≤ Phi b :=
    ((Phi_tendsto_atTop.eventually (eventually_gt_nhds hε.2)).exists).imp fun _ h => h.le
  exact Function.invFun_eq (mem_range_of_exists_le_of_exists_ge Phi_continuous h1 h2)

theorem PhiInv_Phi (x : ℝ) : PhiInv (Phi x) = x :=
  Function.leftInverse_invFun Phi_strictMono.injective x

/-! ### Representation of centered bivariate Gaussian laws -/


/-- The plane `ℝ²` as a Euclidean space. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The covariance matrix of `(q G₀, c G₀ + s G₁)` for independent standard Gaussians. -/
noncomputable def M (q c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q ^ 2, c * q; c * q, c ^ 2 + s ^ 2]

theorem M_posSemidef (q c s : ℝ) : (M q c s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.conjTranspose]
  · simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (q * x 0 + c * x 1), sq_nonneg (s * x 1)]

/-- The law of two independent standard Gaussians. -/
noncomputable def G2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure G2 := by
  unfold G2
  infer_instance

/-- The linear map `(g₀, g₁) ↦ (q g₀, c g₀ + s g₁)`. -/
noncomputable def lin (q c s : ℝ) (g : Fin 2 → ℝ) : E2 :=
  WithLp.toLp 2 ![q * g 0, c * g 0 + s * g 1]

theorem measurable_lin (q c s : ℝ) : Measurable (lin q c s) := by
  unfold lin
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem rep (q c s : ℝ) : multivariateGaussian (0 : E2) (M q c s) = G2.map (lin q c s) := by
  have hm : Measurable (lin q c s) := measurable_lin q c s
  have : IsProbabilityMeasure (G2.map (lin q c s)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_charFun (E := E2)
  ext t
  rw [charFun_multivariateGaussian (M_posSemidef q c s), charFun_apply,
    integral_map hm.aemeasurable (by fun_prop)]
  have key : ∫ g, Complex.exp (↑(inner ℝ (lin q c s g) t) * Complex.I) ∂G2 =
      charFun (G2.map (WithLp.toLp 2)) (WithLp.toLp 2 ![q * t 0 + c * t 1, s * t 1]) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    congr 1
    ext g
    congr 2
    simp [lin, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [key]
  unfold G2
  rw [charFun_pi]
  simp [Fin.prod_univ_two, charFun_gaussianReal, M, dotProduct, Matrix.mulVec]
  rw [← Complex.exp_add]
  congr 1
  ring


theorem measurableSet_quadrant' (a t : ℝ) : MeasurableSet {w : E2 | w 0 ≤ a ∧ w 1 ≤ t} := by
  have h0 : Measurable (fun w : E2 => w 0) := by fun_prop
  have h1 : Measurable (fun w : E2 => w 1) := by fun_prop
  exact (measurableSet_le h0 measurable_const).inter (measurableSet_le h1 measurable_const)

/-! ### Bookkeeping for upper limits -/

/-- `LS f a`: for every `δ > 0` the sequence `f` is eventually at most `a + δ`. -/
def LS (f : ℕ → ℝ) (a : ℝ) : Prop := ∀ δ > 0, ∀ᶠ n in atTop, f n ≤ a + δ

theorem LS.add {f g : ℕ → ℝ} {a b : ℝ} (hf : LS f a) (hg : LS g b) :
    LS (fun n => f n + g n) (a + b) := by
  intro δ hδ
  filter_upwards [hf (δ / 2) (by positivity), hg (δ / 2) (by positivity)] with n h1 h2
  linarith

theorem LS.mono {f g : ℕ → ℝ} {a : ℝ} (hg : LS g a) (h : ∀ᶠ n in atTop, f n ≤ g n) :
    LS f a := by
  intro δ hδ
  filter_upwards [hg δ hδ, h] with n h1 h2
  linarith

theorem LS.le {f : ℕ → ℝ} {a b : ℝ} (hf : LS f a) (h : a ≤ b) : LS f b := by
  intro δ hδ
  filter_upwards [hf δ hδ] with n h1
  linarith

theorem LS.of_tendsto {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) : LS f a := by
  intro δ hδ
  filter_upwards [hf (Iio_mem_nhds (show a < a + δ by linarith))] with n hn
  exact le_of_lt hn

/-! ### The scale `w = n^{1/8}` -/

/-- `w n = n^{1/8}`. -/
noncomputable def w (n : ℕ) : ℝ := √(√(√(n : ℝ)))

/-- `iw n = n^{-1/8}`. -/
noncomputable def iw (n : ℕ) : ℝ := (w n)⁻¹

theorem w_nonneg (n : ℕ) : 0 ≤ w n := Real.sqrt_nonneg _

theorem w_pow4 (n : ℕ) : w n ^ 4 = √(n : ℝ) := by
  unfold w
  have h1 : √(√(√(n : ℝ))) ^ 2 = √(√(n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : √(√(n : ℝ)) ^ 2 = √(n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  calc √(√(√(n : ℝ))) ^ 4 = (√(√(√(n : ℝ))) ^ 2) ^ 2 := by ring
    _ = √(n : ℝ) := by rw [h1, h2]

theorem w_pow8 (n : ℕ) : w n ^ 8 = (n : ℝ) := by
  have h3 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  calc w n ^ 8 = (w n ^ 4) ^ 2 := by ring
    _ = (n : ℝ) := by rw [w_pow4, h3]

theorem w_tendsto : Tendsto w atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

theorem ev_w (W : ℝ) : ∀ᶠ n in atTop, W ≤ w n := w_tendsto.eventually_ge_atTop W

theorem iw_tendsto : Tendsto iw atTop (𝓝 0) := tendsto_inv_atTop_zero.comp w_tendsto

theorem w_mul_iw {n : ℕ} (h : 1 ≤ w n) : w n * iw n = 1 :=
  mul_inv_cancel₀ (by linarith : w n ≠ 0)

theorem iw_pos {n : ℕ} (h : 1 ≤ w n) : 0 < iw n := inv_pos.2 (by linarith)

theorem iw_le_one {n : ℕ} (h : 1 ≤ w n) : iw n ≤ 1 := inv_le_one_of_one_le₀ h

theorem tendsto_iw_pow (k : ℕ) (hk : k ≠ 0) : Tendsto (fun n => iw n ^ k) atTop (𝓝 0) := by
  have := iw_tendsto.pow k
  simpa [hk] using this

theorem tendsto_small (c₀ : ℝ) : Tendsto (fun n => c₀ * iw n ^ 4 + iw n ^ 3) atTop (𝓝 0) := by
  have h := ((tendsto_iw_pow 4 (by norm_num)).const_mul c₀).add (tendsto_iw_pow 3 (by norm_num))
  simpa using h

theorem small_eq {n : ℕ} (h : 1 ≤ w n) (c₀ : ℝ) :
    (c₀ + w n) / w n ^ 4 = c₀ * iw n ^ 4 + iw n ^ 3 := by
  have hw : w n ≠ 0 := by linarith
  unfold iw
  field_simp

/-- Elementary growth: a linear function eventually dominates a constant. -/
theorem ev_lin (d D : ℝ) (hd : 0 < d) : ∀ᶠ n in atTop, D ≤ d * w n := by
  filter_upwards [ev_w (D / d)] with n hn
  rwa [div_le_iff₀ hd, mul_comm] at hn

/-! ### Two ways of bounding `Φ` along a sequence -/

theorem Phi_vanish (T m v s lam : ℕ → ℝ)
    (hv : ∀ᶠ n in atTop, 0 < v n) (hs : ∀ᶠ n in atTop, √(v n) ≤ s n)
    (hm : ∀ᶠ n in atTop, lam n * s n ≤ m n - T n) (hlam : Tendsto lam atTop atTop) :
    LS (fun n => Phi ((T n - m n) / √(v n))) 0 := by
  have h0 : Tendsto (fun n => Phi (-lam n)) atTop (𝓝 0) :=
    Phi_tendsto_atBot.comp (tendsto_neg_atTop_atBot.comp hlam)
  refine (LS.of_tendsto h0).mono ?_
  filter_upwards [hv, hs, hm, hlam.eventually_ge_atTop 0] with n h1 h2 h3 h4
  apply Phi_mono
  have hsv : 0 < √(v n) := Real.sqrt_pos.2 h1
  rw [div_le_iff₀ hsv]
  have := mul_le_mul_of_nonneg_left h2 h4
  linarith

theorem Phi_limit (arg g : ℕ → ℝ) (ℓ ε : ℝ) (harg : ∀ᶠ n in atTop, arg n ≤ g n)
    (hg : Tendsto g atTop (𝓝 ℓ)) (hℓ : Phi ℓ ≤ ε) : LS (fun n => Phi (arg n)) ε := by
  have h0 : Tendsto (fun n => Phi (g n)) atTop (𝓝 (Phi ℓ)) :=
    (Phi_continuous.tendsto ℓ).comp hg
  refine ((LS.of_tendsto h0).le hℓ).mono ?_
  filter_upwards [harg] with n h using Phi_mono h

theorem tendsto_const_div_sqrt (B : ℝ) :
    Tendsto (fun n : ℕ => B / √(n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_exp_neg_w : Tendsto (fun n => 3 * Real.exp (-w n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => Real.exp (-w n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp w_tendsto)
  simpa using h.const_mul 3

theorem tendsto_exp_neg_lin {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-(c * (n : ℝ)))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc))

/-! ### Capacity and dispersion functions -/

theorem capacity_le {x : ℝ} (hx : 0 ≤ x) : capacity x ≤ x / 2 := by
  unfold capacity
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
  linarith

theorem capacity_ge {x : ℝ} (hx : 0 ≤ x) : x / 2 - x ^ 2 / 2 ≤ capacity x := by
  unfold capacity
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
  have h2 : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx 3]
  linarith

theorem capacity_pos {x : ℝ} (hx : 0 < x) : 0 < capacity x := by
  unfold capacity
  have := Real.log_pos (show 1 < 1 + x by linarith)
  linarith

theorem capDiff_eq {S α : ℝ} (hS : 0 < S) (hα : 0 ≤ α) :
    capacity S - capacity (α * S) = (1 / 2) * Real.log ((1 + S) / (1 + α * S)) := by
  unfold capacity
  have h1 : (0 : ℝ) < 1 + α * S := by positivity
  rw [Real.log_div (by positivity) h1.ne']
  ring

theorem capDiff_ge {S α : ℝ} (hS : 0 < S) (hα : 0 ≤ α) :
    (1 - α) * (S / (1 + S)) / 2 ≤ capacity S - capacity (α * S) := by
  rw [capDiff_eq hS hα]
  have h1 : (0 : ℝ) < 1 + α * S := by positivity
  have h2 : (0 : ℝ) < 1 + S := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  have e : 1 - ((1 + S) / (1 + α * S))⁻¹ = (1 - α) * (S / (1 + S)) := by
    field_simp
    ring
  linarith

theorem capDiff_le {S α : ℝ} (hS : 0 < S) (hα : 0 ≤ α) :
    capacity S - capacity (α * S) ≤ (1 - α) * S / (2 * (1 + α * S)) := by
  rw [capDiff_eq hS hα]
  have h1 : (0 : ℝ) < 1 + α * S := by positivity
  have h2 : (0 : ℝ) < 1 + S := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  have e : (1 + S) / (1 + α * S) - 1 = 2 * ((1 - α) * S / (2 * (1 + α * S))) := by
    field_simp
    ring
  linarith

theorem C₂_eq {S α : ℝ} (hS : 0 < S) (hα : 0 ≤ α) :
    C₂ S α = capacity S - capacity (α * S) := by
  rw [capDiff_eq hS hα]
  unfold C₂ capacity
  have h1 : (0 : ℝ) < 1 + α * S := by positivity
  have h2 : 1 + (1 - α) * S / (1 + α * S) = (1 + S) / (1 + α * S) := by
    field_simp
    ring
  rw [h2]

theorem dispersion_pos {x : ℝ} (hx : 0 < x) : 0 < dispersion x := by
  unfold dispersion
  positivity

theorem dispersion_le {x : ℝ} (hx : 0 ≤ x) : dispersion x ≤ x := by
  unfold dispersion
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx hx, pow_nonneg hx 3]

theorem dispersion_le_half {x : ℝ} (hx : 0 ≤ x) : dispersion x ≤ 1 / 2 := by
  unfold dispersion
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx hx]

/-- The common shape of `V₀` and `V₂`. -/
noncomputable def Wf (S α : ℝ) : ℝ :=
  dispersion S + dispersion (α * S) - 2 * crossDispersion (α * S) S

theorem Wf_eq {S α : ℝ} (hS : 0 < S) (hα : 0 ≤ α) :
    Wf S α = (1 - α) * S * (2 * (1 + α * S) * (1 + S) - (1 + S) + (1 + α * S)) /
      (2 * (1 + α * S) ^ 2 * (1 + S) ^ 2) := by
  unfold Wf dispersion crossDispersion
  have h1 : (0 : ℝ) < 1 + α * S := by positivity
  have h2 : (0 : ℝ) < 1 + S := by positivity
  have h3 : α * S + 1 ≠ 0 := by linarith
  have h4 : S + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem aux_XY {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    0 < 2 * X * Y - Y + X ∧ 2 * X * Y - Y + X ≤ 4 * (X ^ 2 * Y ^ 2) := by
  have h1 : 1 ≤ X * Y := by nlinarith
  have h2 : X * Y ≤ X ^ 2 * Y ^ 2 := by nlinarith
  have h3 : X ≤ X * Y := by nlinarith
  constructor <;> nlinarith

theorem Wf_pos {S α : ℝ} (hS : 0 < S) (hα : 0 ≤ α) (hα1 : α < 1) : 0 < Wf S α := by
  rw [Wf_eq hS hα]
  have hX : (1 : ℝ) ≤ 1 + α * S := by nlinarith [mul_nonneg hα hS.le]
  have hY : (1 : ℝ) ≤ 1 + S := by linarith
  have := (aux_XY hX hY).1
  have h1 : 0 < (1 - α) * S := mul_pos (by linarith) hS
  positivity

theorem Wf_le {S α : ℝ} (hS : 0 < S) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    Wf S α ≤ 2 * ((1 - α) * S) := by
  rw [Wf_eq hS hα]
  have hX : (1 : ℝ) ≤ 1 + α * S := by nlinarith [mul_nonneg hα hS.le]
  have hY : (1 : ℝ) ≤ 1 + S := by linarith
  have h := (aux_XY hX hY).2
  have h1 : 0 ≤ (1 - α) * S := mul_nonneg (by linarith) hS.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h h1]

theorem Wf_le_one {S α : ℝ} (hS : 0 < S) (hα : 0 ≤ α) : Wf S α ≤ 1 := by
  unfold Wf
  have h1 := dispersion_le_half hS.le
  have h2 := dispersion_le_half (mul_nonneg hα hS.le)
  have h3 : 0 ≤ crossDispersion (α * S) S := by
    unfold crossDispersion
    have : 0 ≤ α * S := mul_nonneg hα hS.le
    positivity
  linarith

theorem V₀_eq (S α : ℝ) : V₀ S α = Wf S α := rfl

theorem V₂_eq (S α : ℝ) : V₂ S α = Wf S α := rfl

theorem V₁_pos {S α : ℝ} (hS : 0 < S) (hα : 0 < α) : 0 < V₁ S α :=
  dispersion_pos (mul_pos hα hS)

theorem V₁_le {S α : ℝ} (hS : 0 < S) (hα : 0 ≤ α) : V₁ S α ≤ α * S :=
  dispersion_le (mul_nonneg hα hS.le)

theorem V₁_contAt (S a : ℝ) (hS : 0 < S) (ha : 0 ≤ a) : ContinuousAt (V₁ S) a := by
  have h : (2 * (a * S + 1) ^ 2) ≠ 0 := by positivity
  show ContinuousAt (fun α : ℝ => α * S * (α * S + 2) / (2 * (α * S + 1) ^ 2)) a
  fun_prop (disch := assumption)

theorem V₂_contAt (S a : ℝ) (hS : 0 < S) (ha : 0 ≤ a) : ContinuousAt (V₂ S) a := by
  have h : (2 * (a * S + 1) ^ 2) ≠ 0 := by positivity
  have h' : (2 * (a * S + 1) * (S + 1)) ≠ 0 := by positivity
  show ContinuousAt (fun α : ℝ => S * (S + 2) / (2 * (S + 1) ^ 2) +
    α * S * (α * S + 2) / (2 * (α * S + 1) ^ 2) -
    2 * (α * S * (S + 2) / (2 * (α * S + 1) * (S + 1)))) a
  fun_prop (disch := assumption)

theorem V₁₂_contAt (S₁ S₂ ρ a : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (ha : 0 ≤ a) :
    ContinuousAt (fun α => V₁₂ S₁ S₂ α ρ) a := by
  have h : (2 * (a * S₁ + 1) * (a * S₂ + 1)) ≠ 0 := by positivity
  have h' : (2 * (a * S₁ + 1) * (S₂ + 1)) ≠ 0 := by positivity
  show ContinuousAt (fun α : ℝ => ρ * (ρ - 2 * √(S₂ / S₁)) *
    (α * S₁ * (α * S₂ + 2) / (2 * (α * S₁ + 1) * (α * S₂ + 1)) -
      α * S₁ * (S₂ + 2) / (2 * (α * S₁ + 1) * (S₂ + 1)))) a
  fun_prop (disch := assumption)

/-! ### Superposition pairs exist -/

theorem exists_pair (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v := by
  have hna : (0 : ℝ) ≤ n * (1 - α) := mul_nonneg (Nat.cast_nonneg n) (by linarith)
  have hnb : (0 : ℝ) ≤ n * α := mul_nonneg (Nat.cast_nonneg n) hα0
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  refine ⟨√(n * (1 - α)) • EuclideanSpace.single i0 (1 : ℝ),
    √(n * α) • EuclideanSpace.single i1 (1 : ℝ), ?_, ?_, ?_⟩
  · rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hna]
  · rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hnb]
  · rw [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
    simp [hne.symm]

/-! ### Lower semicontinuity of `Ψ` -/

theorem measurableSet_quadrant_lt (a t : ℝ) : MeasurableSet {w : E2 | w 0 < a ∧ w 1 < t} := by
  have h0 : Measurable (fun w : E2 => w 0) := by fun_prop
  have h1 : Measurable (fun w : E2 => w 1) := by fun_prop
  exact (measurableSet_lt h0 measurable_const).inter (measurableSet_lt h1 measurable_const)

theorem null_M (q c s : ℝ) (i : Fin 2) (hpos : 0 < M q c s i i) (t : ℝ) :
    multivariateGaussian (0 : E2) (M q c s) {w | w i = t} = 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : E2)) (M_posSemidef q c s)
    (i := i)
  have hset : {w : E2 | w i = t} = (fun w : E2 => w i) ⁻¹' {t} := rfl
  rw [hset, hmp.measure_preimage (measurableSet_singleton t).nullMeasurableSet]
  have hv : (M q c s i i).toNNReal ≠ 0 := by
    simpa using hpos
  exact gaussianReal_absolutelyContinuous _ hv Real.volume_singleton

theorem Psi_G2 {S₁ S₂ α ρ q c s : ℝ} (hM : dispersionMatrix S₁ S₂ α ρ = M q c s) (x y : ℝ) :
    Psi S₁ S₂ α ρ x y = G2.real {g | q * g 0 ≤ x ∧ c * g 0 + s * g 1 ≤ y} := by
  unfold Psi dispersionLaw
  rw [hM, rep, map_measureReal_apply (measurable_lin q c s) (measurableSet_quadrant' x y)]
  congr 1

theorem Psi_open {S₁ S₂ α ρ q c s : ℝ} (hM : dispersionMatrix S₁ S₂ α ρ = M q c s)
    (hq : 0 < q) (hs : 0 < s) (x y : ℝ) :
    Psi S₁ S₂ α ρ x y = G2.real {g | q * g 0 < x ∧ c * g 0 + s * g 1 < y} := by
  have h0 : 0 < M q c s 0 0 := by
    simp [M]
    positivity
  have h1 : 0 < M q c s 1 1 := by
    simp [M]
    positivity
  have n0 := null_M q c s 0 h0 x
  have n1 := null_M q c s 1 h1 y
  unfold Psi dispersionLaw
  rw [hM]
  have hsub : {w : E2 | w 0 ≤ x ∧ w 1 ≤ y} ⊆
      {w : E2 | w 0 < x ∧ w 1 < y} ∪ ({w : E2 | w 0 = x} ∪ {w : E2 | w 1 = y}) := by
    intro w hw
    by_cases hx : w 0 = x
    · exact Or.inr (Or.inl hx)
    · by_cases hy : w 1 = y
      · exact Or.inr (Or.inr hy)
      · exact Or.inl ⟨lt_of_le_of_ne hw.1 hx, lt_of_le_of_ne hw.2 hy⟩
  have hsub' : {w : E2 | w 0 < x ∧ w 1 < y} ⊆ {w : E2 | w 0 ≤ x ∧ w 1 ≤ y} :=
    fun w hw => ⟨hw.1.le, hw.2.le⟩
  have hnull : multivariateGaussian (0 : E2) (M q c s)
      ({w : E2 | w 0 = x} ∪ {w : E2 | w 1 = y}) = 0 := measure_union_null n0 n1
  have heq : multivariateGaussian (0 : E2) (M q c s) {w : E2 | w 0 ≤ x ∧ w 1 ≤ y} =
      multivariateGaussian (0 : E2) (M q c s) {w : E2 | w 0 < x ∧ w 1 < y} := by
    refine le_antisymm ?_ (measure_mono hsub')
    calc multivariateGaussian (0 : E2) (M q c s) {w : E2 | w 0 ≤ x ∧ w 1 ≤ y}
        ≤ _ := measure_mono hsub
      _ ≤ multivariateGaussian (0 : E2) (M q c s) {w : E2 | w 0 < x ∧ w 1 < y} +
          multivariateGaussian (0 : E2) (M q c s)
            ({w : E2 | w 0 = x} ∪ {w : E2 | w 1 = y}) := measure_union_le _ _
      _ = _ := by rw [hnull, add_zero]
  unfold Measure.real
  rw [heq, rep, Measure.map_apply (measurable_lin q c s) (measurableSet_quadrant_lt x y)]
  congr 1

/-- The three parameters of the representation of `Σ_α(ρ)`. -/
noncomputable def qf (S₁ α : ℝ) : ℝ := √(V₁ S₁ α)

noncomputable def cf (S₁ S₂ ρ α : ℝ) : ℝ := V₁₂ S₁ S₂ α ρ / qf S₁ α

noncomputable def sf (S₁ S₂ ρ α : ℝ) : ℝ := √(V₂ S₂ α - cf S₁ S₂ ρ α ^ 2)

theorem disp_rep {S₁ S₂ α ρ : ℝ} (hS₂ : 0 < S₂) (hS : S₂ < S₁) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    0 < qf S₁ α ∧ 0 < V₂ S₂ α - cf S₁ S₂ ρ α ^ 2 ∧
      dispersionMatrix S₁ S₂ α ρ = M (qf S₁ α) (cf S₁ S₂ ρ α) (sf S₁ S₂ ρ α) := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  have hV₁ : 0 < V₁ S₁ α := V₁_pos hS₁ hα.1
  have hPD := (gaussian_characterization S₁ S₂ hS₂ hS α ρ ⟨hα.1.le, hα.2.le⟩ hρ).2.1 hα
  have hdet := hPD.det_pos
  unfold dispersionMatrix at hdet
  rw [Matrix.det_fin_two_of] at hdet
  have hq : 0 < qf S₁ α := Real.sqrt_pos.2 hV₁
  have hc2 : cf S₁ S₂ ρ α ^ 2 = V₁₂ S₁ S₂ α ρ ^ 2 / V₁ S₁ α := by
    unfold cf qf
    rw [div_pow, Real.sq_sqrt hV₁.le]
  have hpos : 0 < V₂ S₂ α - cf S₁ S₂ ρ α ^ 2 := by
    rw [hc2, sub_pos, div_lt_iff₀ hV₁]
    nlinarith
  refine ⟨hq, hpos, ?_⟩
  unfold dispersionMatrix M
  have e1 : V₁ S₁ α = qf S₁ α ^ 2 := by
    unfold qf
    rw [Real.sq_sqrt hV₁.le]
  have e2 : V₁₂ S₁ S₂ α ρ = cf S₁ S₂ ρ α * qf S₁ α := by
    unfold cf
    rw [div_mul_cancel₀ _ hq.ne']
  have e3 : V₂ S₂ α = cf S₁ S₂ ρ α ^ 2 + sf S₁ S₂ ρ α ^ 2 := by
    unfold sf
    rw [Real.sq_sqrt hpos.le]
    ring
  rw [← e1, ← e2, ← e3]

theorem Psi_lsc {S₁ S₂ ρ α : ℝ} (hS₂ : 0 < S₂) (hS : S₂ < S₁) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (as xs ys : ℕ → ℝ) (x y : ℝ)
    (has : Tendsto as atTop (𝓝 α)) (hx : Tendsto xs atTop (𝓝 x))
    (hy : Tendsto ys atTop (𝓝 y)) :
    LS (fun n => -Psi S₁ S₂ (as n) ρ (xs n) (ys n)) (-Psi S₁ S₂ α ρ x y) := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  obtain ⟨hq0, hs0, hM0⟩ := disp_rep hS₂ hS hα hρ
  have hV₁ : 0 < V₁ S₁ α := V₁_pos hS₁ hα.1
  -- continuity of the parameters
  have cq : ContinuousAt (qf S₁) α :=
    Real.continuous_sqrt.continuousAt.comp (V₁_contAt S₁ α hS₁ hα.1.le)
  have cc : ContinuousAt (cf S₁ S₂ ρ) α :=
    (V₁₂_contAt S₁ S₂ ρ α hS₁ hS₂ hα.1.le).div cq hq0.ne'
  have cs : ContinuousAt (sf S₁ S₂ ρ) α :=
    Real.continuous_sqrt.continuousAt.comp ((V₂_contAt S₂ α hS₂ hα.1.le).sub (cc.pow 2))
  have tq : Tendsto (fun n => qf S₁ (as n)) atTop (𝓝 (qf S₁ α)) := cq.tendsto.comp has
  have tc : Tendsto (fun n => cf S₁ S₂ ρ (as n)) atTop (𝓝 (cf S₁ S₂ ρ α)) :=
    cc.tendsto.comp has
  have ts : Tendsto (fun n => sf S₁ S₂ ρ (as n)) atTop (𝓝 (sf S₁ S₂ ρ α)) :=
    cs.tendsto.comp has
  have hmem : ∀ᶠ n in atTop, as n ∈ Ioo (0 : ℝ) 1 := has (Ioo_mem_nhds hα.1 hα.2)
  set q := qf S₁ α
  set c := cf S₁ S₂ ρ α
  set s := sf S₁ S₂ ρ α
  have hs : 0 < s := Real.sqrt_pos.2 hs0
  let U : Set (Fin 2 → ℝ) := {g | q * g 0 < x ∧ c * g 0 + s * g 1 < y}
  let E : ℕ → Set (Fin 2 → ℝ) := fun n =>
    {g | qf S₁ (as n) * g 0 ≤ xs n ∧ cf S₁ S₂ ρ (as n) * g 0 + sf S₁ S₂ ρ (as n) * g 1 ≤ ys n}
  let F : ℕ → Set (Fin 2 → ℝ) := fun N => ⋂ n, ⋂ (_ : N ≤ n), E n
  have hF : Monotone F := fun N N' h g hg => by
    simp only [F, mem_iInter] at hg ⊢
    exact fun n hn => hg n (h.trans hn)
  have hU : U ⊆ ⋃ N, F N := by
    intro g hg
    have e1 : ∀ᶠ n in atTop, qf S₁ (as n) * g 0 < xs n :=
      (tq.mul_const (g 0)).eventually_lt hx hg.1
    have e2 : ∀ᶠ n in atTop,
        cf S₁ S₂ ρ (as n) * g 0 + sf S₁ S₂ ρ (as n) * g 1 < ys n :=
      ((tc.mul_const (g 0)).add (ts.mul_const (g 1))).eventually_lt hy hg.2
    obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and e2)
    refine mem_iUnion.2 ⟨N, ?_⟩
    simp only [F, mem_iInter]
    exact fun n hn => ⟨(hN n hn).1.le, (hN n hn).2.le⟩
  have htend : Tendsto (fun N => G2.real (F N)) atTop (𝓝 (G2.real (⋃ N, F N))) :=
    (ENNReal.tendsto_toReal (measure_ne_top G2 _)).comp (tendsto_measure_iUnion_atTop hF)
  have hUle : Psi S₁ S₂ α ρ x y ≤ G2.real (⋃ N, F N) := by
    rw [Psi_open hM0 hq0 hs x y]
    exact measureReal_mono hU (measure_ne_top G2 _)
  intro δ hδ
  obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds
    (show G2.real (⋃ N, F N) - δ < G2.real (⋃ N, F N) by linarith))).exists
  filter_upwards [eventually_ge_atTop N, hmem] with n hn hm
  obtain ⟨_, _, hMn⟩ := disp_rep hS₂ hS hm hρ
  rw [Psi_G2 hMn]
  have hsub : F N ⊆ E n := fun g hg => by
    simp only [F, mem_iInter] at hg
    exact hg n hn
  have := measureReal_mono hsub (measure_ne_top G2 _)
  change G2.real (F N) ≤ G2.real {g | qf S₁ (as n) * g 0 ≤ xs n ∧
    cf S₁ S₂ ρ (as n) * g 0 + sf S₁ S₂ ρ (as n) * g 1 ≤ ys n} at this
  linarith

/-! ### The three imported statements as hypotheses -/

/-- The conclusion of Lemma 3 for given constants. -/
def FBL (S₁ S₂ K c : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
    ∀ M₁ M₂ : ℕ, 0 < M₁ → 0 < M₂ → ∀ γ : ℝ, 0 < γ →
      ∃ code : AugCode n M₁ M₂,
        (∀ m₁ m₂, ‖code.encoder m₁ m₂‖ ^ 2 = (n : ℝ)) ∧
        ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v →
          code.augAvgError S₁ S₂ ρ ≤
            1 - (noiseLaw S₁ S₂ ρ n).real
                  {z | Real.log M₁ + Real.log K + γ < info₁ S₁ α u v z ∧
                       Real.log M₂ + Real.log K + γ < info₂ S₂ α u v z}
              + (noiseLaw S₁ S₂ ρ n).real
                  {z | info₀ S₁ α u v z ≤ Real.log M₂ + Real.log K + γ}
              + 3 * Real.exp (-γ) + Real.exp (-(c * n))

/-- The scalar Berry–Esseen bounds (57) with constant `B`. -/
def SBE (S₁ S₂ B : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
    ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v → ∀ t : ℝ,
      |(noiseLaw S₁ S₂ ρ n).real {z | info₀ S₁ α u v z ≤ t} -
          Phi ((t - n * C₀ S₁ α) / Real.sqrt (n * V₀ S₁ α))| ≤ B / Real.sqrt n ∧
      |(noiseLaw S₁ S₂ ρ n).real {z | info₁ S₁ α u v z ≤ t} -
          Phi ((t - n * C₁ S₁ α) / Real.sqrt (n * V₁ S₁ α))| ≤ B / Real.sqrt n ∧
      |(noiseLaw S₁ S₂ ρ n).real {z | info₂ S₂ α u v z ≤ t} -
          Phi ((t - n * C₂ S₂ α) / Real.sqrt (n * V₂ S₂ α))| ≤ B / Real.sqrt n

/-- The bivariate Berry–Esseen bound (58) on `[a, b]` with constant `B`. -/
def BBE (S₁ S₂ a b B : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Icc a b, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
    ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v → ∀ t₁ t₂ : ℝ,
      |(noiseLaw S₁ S₂ ρ n).real {z | t₁ < info₁ S₁ α u v z ∧ t₂ < info₂ S₂ α u v z} -
          Psi S₁ S₂ α ρ ((n * C₁ S₁ α - t₁) / Real.sqrt n)
            ((n * C₂ S₂ α - t₂) / Real.sqrt n)| ≤ B / Real.sqrt n

/-! ### Message sizes -/

theorem ceil_pos (X : ℝ) : 0 < ⌈Real.exp X⌉₊ := Nat.ceil_pos.2 (Real.exp_pos X)

theorem log_ceil_ge (X : ℝ) : X ≤ Real.log (⌈Real.exp X⌉₊ : ℝ) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast ceil_pos X)]
  exact Nat.le_ceil _

theorem log_ceil_le {X : ℝ} (hX : 0 ≤ X) :
    Real.log (⌈Real.exp X⌉₊ : ℝ) ≤ X + Real.log 2 := by
  have h1 : (⌈Real.exp X⌉₊ : ℝ) ≤ Real.exp X + 1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos X).le).le
  have h2 : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
  have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := by exact_mod_cast ceil_pos X
  calc Real.log ⌈Real.exp X⌉₊ ≤ Real.log (2 * Real.exp X) :=
        Real.log_le_log hpos (by linarith)
    _ = X + Real.log 2 := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos X).ne', Real.log_exp]
        ring

/-! ### Assembling a code sequence -/

/-- A code with constant decoders, used at the finitely many small blocklengths. -/
noncomputable def trivCode (n M₁ M₂ : ℕ) (h₁ : 0 < M₁) (h₂ : 0 < M₂) : AugCode n M₁ M₂ where
  encoder := fun _ _ => 0
  decoder₁ := fun _ => ⟨0, h₁⟩
  decoder₂ := fun _ => ⟨0, h₂⟩
  measurable_decoder₁ := measurable_const
  measurable_decoder₂ := measurable_const
  power_le := fun _ _ => by simp
  decoder₁₂ := fun _ => ⟨0, h₂⟩
  measurable_decoder₁₂ := measurable_const

theorem rate_le (X : ℕ → ℝ) (R L : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) * R + √(n : ℝ) * L ≤ X n) :
    (L : EReal) ≤ liminf (secondOrderRate (fun n => ⌈Real.exp (X n)⌉₊) R) atTop := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  unfold secondOrderRate
  rw [EReal.coe_le_coe_iff]
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  rw [le_div_iff₀ hs]
  have := log_ceil_ge (X n)
  linarith

theorem assemble {S₁ S₂ ρ ε : ℝ} {R L : ℝ × ℝ} (X₁ X₂ b : ℕ → ℝ)
    (hex : ∀ᶠ n : ℕ in atTop, ∃ code : AugCode n ⌈Real.exp (X₁ n)⌉₊ ⌈Real.exp (X₂ n)⌉₊,
      code.augAvgError S₁ S₂ ρ ≤ b n)
    (hb : LS b ε)
    (h1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * R.1 + √(n : ℝ) * L.1 ≤ X₁ n)
    (h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * R.2 + √(n : ℝ) * L.2 ≤ X₂ n) :
    AugAchievable S₁ S₂ ρ ε R L := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hex
  let c : ∀ n, AugCode n ⌈Real.exp (X₁ n)⌉₊ ⌈Real.exp (X₂ n)⌉₊ := fun n =>
    if h : N ≤ n then Classical.choose (hN n h) else trivCode n _ _ (ceil_pos _) (ceil_pos _)
  have hc : ∀ n, N ≤ n → (c n).augAvgError S₁ S₂ ρ ≤ b n := fun n h => by
    simp only [c, dif_pos h]
    exact Classical.choose_spec (hN n h)
  refine ⟨_, _, c, rate_le X₁ R.1 L.1 h1, rate_le X₂ R.2 L.2 h2, ?_⟩
  have key : ∀ δ > 0, limsup (fun n => (((c n).augAvgError S₁ S₂ ρ : ℝ) : EReal)) atTop ≤
      ((ε + δ : ℝ) : EReal) := by
    intro δ hδ
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hb δ hδ, eventually_ge_atTop N] with n h1 h2
    exact EReal.coe_le_coe_iff.2 ((hc n h2).trans h1)
  generalize limsup (fun n => (((c n).augAvgError S₁ S₂ ρ : ℝ) : EReal)) atTop = x at key
  induction x using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (key 1 one_pos) (not_le.2 (EReal.coe_lt_top _))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    exact EReal.coe_le_coe_iff.1 (key δ hδ)

/-! ### Error bounds for one blocklength -/

theorem one_sub_inter_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f g : Ω → ℝ) (s t : ℝ) :
    1 - μ.real {z | s < f z ∧ t < g z} ≤ μ.real {z | f z ≤ s} + μ.real {z | g z ≤ t} := by
  have hsub : (univ : Set Ω) ⊆ {z | s < f z ∧ t < g z} ∪ ({z | f z ≤ s} ∪ {z | g z ≤ t}) := by
    intro z _
    by_cases h1 : f z ≤ s
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : g z ≤ t
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
  have h1 : μ.real univ ≤ μ.real ({z | s < f z ∧ t < g z} ∪ ({z | f z ≤ s} ∪ {z | g z ≤ t})) :=
    measureReal_mono hsub (measure_ne_top μ _)
  have h2 := measureReal_union_le (μ := μ) {z | s < f z ∧ t < g z}
    ({z | f z ≤ s} ∪ {z | g z ≤ t})
  have h3 := measureReal_union_le (μ := μ) {z | f z ≤ s} {z | g z ≤ t}
  rw [probReal_univ] at h1
  linarith

section engine

variable {S₁ S₂ K c B : ℝ} {n₀ : ℕ}

/-- Lemma 3 with message sizes `⌈e^{X_j}⌉` and thresholds written in terms of `X_j`. -/
theorem engineA (H3 : FBL S₁ S₂ K c n₀) (h3 : 3 ≤ n₀) {n : ℕ} (hn : n₀ ≤ n) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {X₁ X₂ γ : ℝ}
    (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (hγ : 0 < γ) :
    ∃ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v ∧
      ∃ code : AugCode n ⌈Real.exp X₁⌉₊ ⌈Real.exp X₂⌉₊,
        code.augAvgError S₁ S₂ ρ ≤
          1 - (noiseLaw S₁ S₂ ρ n).real
                {z | X₁ + (Real.log 2 + Real.log K) + γ < info₁ S₁ α u v z ∧
                     X₂ + (Real.log 2 + Real.log K) + γ < info₂ S₂ α u v z}
            + (noiseLaw S₁ S₂ ρ n).real
                {z | info₀ S₁ α u v z ≤ X₂ + (Real.log 2 + Real.log K) + γ}
            + 3 * Real.exp (-γ) + Real.exp (-(c * n)) := by
  obtain ⟨u, v, huv⟩ := exists_pair n (by omega) α hα.1.le hα.2.le
  obtain ⟨code, -, hcode⟩ := H3 n hn α hα ρ hρ _ _ (ceil_pos X₁) (ceil_pos X₂) γ hγ
  refine ⟨u, v, huv, code, (hcode u v huv).trans ?_⟩
  have l1 := log_ceil_le hX₁
  have l2 := log_ceil_le hX₂
  have m1 : (noiseLaw S₁ S₂ ρ n).real
      {z | X₁ + (Real.log 2 + Real.log K) + γ < info₁ S₁ α u v z ∧
           X₂ + (Real.log 2 + Real.log K) + γ < info₂ S₂ α u v z} ≤
      (noiseLaw S₁ S₂ ρ n).real
      {z | Real.log (⌈Real.exp X₁⌉₊ : ℝ) + Real.log K + γ < info₁ S₁ α u v z ∧
           Real.log (⌈Real.exp X₂⌉₊ : ℝ) + Real.log K + γ < info₂ S₂ α u v z} := by
    refine measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have m2 : (noiseLaw S₁ S₂ ρ n).real
      {z | info₀ S₁ α u v z ≤ Real.log (⌈Real.exp X₂⌉₊ : ℝ) + Real.log K + γ} ≤
      (noiseLaw S₁ S₂ ρ n).real
      {z | info₀ S₁ α u v z ≤ X₂ + (Real.log 2 + Real.log K) + γ} := by
    refine measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)
    have : info₀ S₁ α u v z ≤ Real.log (⌈Real.exp X₂⌉₊ : ℝ) + Real.log K + γ := hz
    show info₀ S₁ α u v z ≤ X₂ + (Real.log 2 + Real.log K) + γ
    linarith
  linarith

/-- The bound used at the two corner points: three scalar tests. -/
theorem engineB (H3 : FBL S₁ S₂ K c n₀) (h3 : 3 ≤ n₀) (hB : SBE S₁ S₂ B) {n : ℕ}
    (hn : n₀ ≤ n) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {X₁ X₂ γ : ℝ} (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (hγ : 0 < γ) :
    ∃ code : AugCode n ⌈Real.exp X₁⌉₊ ⌈Real.exp X₂⌉₊,
      code.augAvgError S₁ S₂ ρ ≤
        Phi ((X₁ + (Real.log 2 + Real.log K) + γ - n * C₁ S₁ α) / √(n * V₁ S₁ α))
        + Phi ((X₂ + (Real.log 2 + Real.log K) + γ - n * C₂ S₂ α) / √(n * V₂ S₂ α))
        + Phi ((X₂ + (Real.log 2 + Real.log K) + γ - n * C₀ S₁ α) / √(n * V₀ S₁ α))
        + 3 * (B / √(n : ℝ)) + 3 * Real.exp (-γ) + Real.exp (-(c * n)) := by
  obtain ⟨u, v, huv, code, hcode⟩ := engineA H3 h3 hn hα hρ hX₁ hX₂ hγ
  refine ⟨code, hcode.trans ?_⟩
  have hn3 : 3 ≤ n := h3.trans hn
  have b1 := abs_le.1 (hB n hn3 α hα ρ hρ u v huv (X₁ + (Real.log 2 + Real.log K) + γ)).2.1
  have b2 := abs_le.1 (hB n hn3 α hα ρ hρ u v huv (X₂ + (Real.log 2 + Real.log K) + γ)).2.2
  have b0 := abs_le.1 (hB n hn3 α hα ρ hρ u v huv (X₂ + (Real.log 2 + Real.log K) + γ)).1
  have hu := one_sub_inter_le (noiseLaw S₁ S₂ ρ n) (info₁ S₁ α u v) (info₂ S₂ α u v)
    (X₁ + (Real.log 2 + Real.log K) + γ) (X₂ + (Real.log 2 + Real.log K) + γ)
  linarith [b1.2, b2.2, b0.2]

/-- The bound used in the interior: one bivariate test and one scalar test. -/
theorem engineC {a b B' : ℝ} (H3 : FBL S₁ S₂ K c n₀) (h3 : 3 ≤ n₀) (hB : SBE S₁ S₂ B)
    (hB' : BBE S₁ S₂ a b B') {n : ℕ}
    (hn : n₀ ≤ n) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hα' : α ∈ Icc a b) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {X₁ X₂ γ : ℝ} (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (hγ : 0 < γ) :
    ∃ code : AugCode n ⌈Real.exp X₁⌉₊ ⌈Real.exp X₂⌉₊,
      code.augAvgError S₁ S₂ ρ ≤
        1 + -Psi S₁ S₂ α ρ
            ((n * C₁ S₁ α - (X₁ + (Real.log 2 + Real.log K) + γ)) / √(n : ℝ))
            ((n * C₂ S₂ α - (X₂ + (Real.log 2 + Real.log K) + γ)) / √(n : ℝ))
        + B' / √(n : ℝ)
        + Phi ((X₂ + (Real.log 2 + Real.log K) + γ - n * C₀ S₁ α) / √(n * V₀ S₁ α))
        + B / √(n : ℝ) + 3 * Real.exp (-γ) + Real.exp (-(c * n)) := by
  obtain ⟨u, v, huv, code, hcode⟩ := engineA H3 h3 hn hα hρ hX₁ hX₂ hγ
  refine ⟨code, hcode.trans ?_⟩
  have hn3 : 3 ≤ n := h3.trans hn
  have b0 := abs_le.1 (hB n hn3 α hα ρ hρ u v huv (X₂ + (Real.log 2 + Real.log K) + γ)).1
  have b12 := abs_le.1 (hB' n hn3 α hα' ρ hρ u v huv (X₁ + (Real.log 2 + Real.log K) + γ)
    (X₂ + (Real.log 2 + Real.log K) + γ))
  linarith [b0.2, b12.1]

end engine

/-! ### Generic asymptotic tools on the scale `w` -/

theorem scale_ids {n : ℕ} (h : 1 ≤ w n) (a : ℝ) :
    (n : ℝ) = w n ^ 8 ∧ √(n : ℝ) = w n ^ 4 ∧
    w n ^ 8 * ((a + iw n) * iw n ^ 4) = w n ^ 4 * a + w n ^ 3 ∧
    w n ^ 8 * ((a + iw n) * iw n ^ 4) ^ 2 = (a + iw n) ^ 2 ∧
    w n ^ 4 * (a + iw n) = w n ^ 4 * a + w n ^ 3 ∧
    w n ^ 4 * iw n ^ 4 = 1 ∧ w n ^ 4 * iw n ^ 3 = w n := by
  have hI := w_mul_iw h
  have h4 : w n ^ 4 * iw n ^ 4 = 1 := by rw [← mul_pow, hI, one_pow]
  have h5 : w n ^ 5 * iw n ^ 5 = 1 := by rw [← mul_pow, hI, one_pow]
  have h8 : w n ^ 8 * iw n ^ 8 = 1 := by rw [← mul_pow, hI, one_pow]
  have h3 : w n ^ 3 * iw n ^ 3 = 1 := by rw [← mul_pow, hI, one_pow]
  refine ⟨(w_pow8 n).symm, (w_pow4 n).symm, ?_, ?_, ?_, h4, ?_⟩
  · linear_combination (w n ^ 4 * a) * h4 + w n ^ 3 * h5
  · linear_combination (a + iw n) ^ 2 * h8
  · linear_combination w n ^ 3 * hI
  · linear_combination w n * h3

theorem sqrt_n_mul (n : ℕ) (V : ℝ) : √((n : ℝ) * V) = w n ^ 4 * √V := by
  rw [Real.sqrt_mul (Nat.cast_nonneg n), w_pow4]

theorem lim_arg {num G W sV : ℝ} (hW : 0 < W) (hsV : 0 < sV) (h : num ≤ W * G) :
    num / (W * sV) ≤ G / sV := by
  rw [div_le_div_iff₀ (mul_pos hW hsV) hsV]
  nlinarith [mul_le_mul_of_nonneg_right h hsV.le]

theorem van3 (T m v : ℕ → ℝ) (A κ D : ℝ) (hA : 0 < A) (hκ : 0 < κ)
    (hv : ∀ᶠ n in atTop, 0 < v n) (hs : ∀ᶠ n in atTop, v n ≤ w n ^ 4 * κ ^ 2)
    (hm : ∀ᶠ n in atTop, A * w n ^ 3 - D - w n ≤ m n - T n) :
    LS (fun n => Phi ((T n - m n) / √(v n))) 0 := by
  refine Phi_vanish T m v (fun n => w n ^ 2 * κ) (fun n => A / (2 * κ) * w n) hv ?_ ?_ ?_
  · filter_upwards [hs] with n h
    have := w_nonneg n
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc v n ≤ w n ^ 4 * κ ^ 2 := h
      _ = (w n ^ 2 * κ) ^ 2 := by ring
  · filter_upwards [hm, ev_w 1, ev_lin (A / 2) (|D| + 1) (by positivity)] with n h h1 h2
    have e : A / (2 * κ) * w n * (w n ^ 2 * κ) = A / 2 * w n ^ 3 := by
      field_simp
    rw [e]
    have hw2 : 1 ≤ w n ^ 2 := one_le_pow₀ h1
    have h3 : (|D| + 1) * w n ^ 2 ≤ A / 2 * w n * w n ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : |D| ≤ |D| * w n ^ 2 := le_mul_of_one_le_right (abs_nonneg D) hw2
    have h5 : w n ≤ w n ^ 2 := by nlinarith
    have h6 := le_abs_self D
    linarith
  · exact w_tendsto.const_mul_atTop (by positivity)

theorem van8 (T m v : ℕ → ℝ) (d E D : ℝ) (hd : 0 < d)
    (hv : ∀ᶠ n in atTop, 0 < v n) (hs : ∀ᶠ n in atTop, v n ≤ w n ^ 8)
    (hm : ∀ᶠ n in atTop, d * w n ^ 8 - E * w n ^ 4 - D - w n ≤ m n - T n) :
    LS (fun n => Phi ((T n - m n) / √(v n))) 0 := by
  refine Phi_vanish T m v (fun n => w n ^ 4) (fun n => w n) hv ?_ ?_ w_tendsto
  · filter_upwards [hs] with n h
    have := w_nonneg n
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc v n ≤ w n ^ 8 := h
      _ = (w n ^ 4) ^ 2 := by ring
  · filter_upwards [hm, ev_w 1, ev_lin d (|E| + |D| + 2) hd] with n h h1 h2
    have hw : 0 ≤ w n := by linarith
    have p7 : (1 : ℝ) ≤ w n ^ 7 := one_le_pow₀ h1
    have h3 : (|E| + |D| + 2) * w n ^ 7 ≤ d * w n * w n ^ 7 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have q5 : w n ^ 5 ≤ w n ^ 7 := pow_le_pow_right₀ h1 (by norm_num)
    have q4 : w n ^ 4 ≤ w n ^ 7 := pow_le_pow_right₀ h1 (by norm_num)
    have q1 : w n ≤ w n ^ 7 := by
      simpa using pow_le_pow_right₀ h1 (show 1 ≤ 7 by norm_num)
    have a1 : E * w n ^ 4 ≤ |E| * w n ^ 7 :=
      (mul_le_mul_of_nonneg_right (le_abs_self E) (by positivity)).trans
        (mul_le_mul_of_nonneg_left q4 (abs_nonneg E))
    have a2 : D ≤ |D| * w n ^ 7 :=
      (le_abs_self D).trans (le_mul_of_one_le_right (abs_nonneg D) p7)
    linarith

theorem slope_lim {f : ℝ → ℝ} {f' α : ℝ} (hf : HasDerivAt f f' α) (β : ℝ) :
    Tendsto (fun n => w n ^ 4 * (f (α + β * iw n ^ 4) - f α)) atTop (𝓝 (β * f')) := by
  by_cases hβ : β = 0
  · subst hβ
    simp
  have ht : Tendsto (fun n => β * iw n ^ 4) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_iw_pow 4 (by norm_num)).const_mul β
    · filter_upwards [ev_w 1] with n h
      exact mul_ne_zero hβ (pow_ne_zero _ (iw_pos h).ne')
  have h := ((hasDerivAt_iff_tendsto_slope_zero.1 hf).comp ht).const_mul β
  refine h.congr' ?_
  filter_upwards [ev_w 1] with n hn
  have hw : w n ≠ 0 := by linarith
  have e : β * (β * iw n ^ 4)⁻¹ = w n ^ 4 := by
    unfold iw
    field_simp
  simp only [Function.comp, smul_eq_mul]
  rw [← mul_assoc, e]

/-! ### The corner point `(0, C(S₂))` -/

/-- The power split `α_n = (a + n^{-1/8}) / √n` used at the corner `α = 0`. -/
noncomputable def alB (a : ℝ) (n : ℕ) : ℝ := (a + iw n) * iw n ^ 4

theorem alB_mem (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ n in atTop, 1 ≤ w n ∧ alB a n ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [ev_w 1, ev_w (a + 2)] with n h1 h2
  have hI := iw_pos h1
  have hw : 0 < w n := by linarith
  obtain ⟨-, -, e3, -, -, -, -⟩ := scale_ids h1 a
  refine ⟨h1, by unfold alB; positivity, ?_⟩
  have q3 : w n ^ 3 ≤ w n ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have q5 : w n ^ 5 ≤ w n ^ 8 := pow_le_pow_right₀ h1 (by norm_num)
  have hh : (a + 1) * w n ^ 4 < w n * w n ^ 4 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have : w n ^ 8 * alB a n < w n ^ 8 * 1 := by
    unfold alB
    rw [e3]
    linarith
  exact lt_of_mul_lt_mul_left this (by positivity)

theorem alB_tendsto (a : ℝ) : Tendsto (alB a) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := a).add iw_tendsto).mul (tendsto_iw_pow 4 (by norm_num))
  rw [mul_zero] at h
  exact h

theorem B_van1 {S₁ : ℝ} (hS₁ : 0 < S₁) (a Lp c₀ : ℝ) (ha0 : 0 ≤ a) (haS : a * S₁ = 2 * Lp) :
    LS (fun n => Phi ((w n ^ 4 * Lp + c₀ + w n - n * C₁ S₁ (alB a n)) /
      √(n * V₁ S₁ (alB a n)))) 0 := by
  refine van3 _ _ _ (S₁ / 2) (√((a + 1) * S₁)) ((a + 1) ^ 2 * S₁ ^ 2 / 2 + c₀) (by positivity)
    (Real.sqrt_pos.2 (by positivity)) ?_ ?_ ?_
  · filter_upwards [alB_mem a ha0] with n ⟨h1, hα⟩
    obtain ⟨e1, -⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    have : (0 : ℝ) < n := by
      rw [e1]
      exact pow_pos hw 8
    exact mul_pos this (V₁_pos hS₁ hα.1)
  · filter_upwards [alB_mem a ha0] with n ⟨h1, hα⟩
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    rw [Real.sq_sqrt (by positivity), e1]
    have hV := V₁_le hS₁ hα.1.le
    have h8 := mul_le_mul_of_nonneg_left hV (pow_nonneg hw.le 8)
    have q : w n ^ 3 ≤ w n ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have e3' : w n ^ 8 * (alB a n * S₁) = (w n ^ 4 * a + w n ^ 3) * S₁ := by
      unfold alB
      linear_combination S₁ * e3
    rw [e3'] at h8
    have := mul_le_mul_of_nonneg_right q hS₁.le
    linarith
  · filter_upwards [alB_mem a ha0] with n ⟨h1, hα⟩
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    have hI := iw_pos h1
    have hI1 := iw_le_one h1
    have hcap := capacity_ge (x := alB a n * S₁) (mul_nonneg hα.1.le hS₁.le)
    have h8 := mul_le_mul_of_nonneg_left hcap (pow_nonneg hw.le 8)
    have e : w n ^ 8 * (alB a n * S₁ / 2 - (alB a n * S₁) ^ 2 / 2) =
        w n ^ 4 * Lp + w n ^ 3 * S₁ / 2 - (a + iw n) ^ 2 * S₁ ^ 2 / 2 := by
      unfold alB
      linear_combination (S₁ / 2) * e3 - (S₁ ^ 2 / 2) * e4 + (w n ^ 4 / 2) * haS
    rw [e] at h8
    have hθ : (a + iw n) ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hθ' := mul_le_mul_of_nonneg_right hθ (by positivity : (0 : ℝ) ≤ S₁ ^ 2 / 2)
    rw [e1]
    show S₁ / 2 * w n ^ 3 - ((a + 1) ^ 2 * S₁ ^ 2 / 2 + c₀) - w n ≤
      w n ^ 8 * capacity (alB a n * S₁) - (w n ^ 4 * Lp + c₀ + w n)
    linarith

theorem B_van0 {S₁ S₂ : ℝ} (hS₂ : 0 < S₂) (hS : S₂ < S₁) (a L₂ c₀ : ℝ) (ha0 : 0 ≤ a) :
    LS (fun n => Phi ((n * capacity S₂ + w n ^ 4 * L₂ + c₀ + w n - n * C₀ S₁ (alB a n)) /
      √(n * V₀ S₁ (alB a n)))) 0 := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  have hd : 0 < capacity S₁ - capacity S₂ := by
    unfold capacity
    have := Real.log_lt_log (by linarith : (0 : ℝ) < 1 + S₂) (by linarith : 1 + S₂ < 1 + S₁)
    linarith
  refine van8 _ _ _ (capacity S₁ - capacity S₂) (a * S₁ / 2 + S₁ / 2 + L₂) c₀ hd ?_ ?_ ?_
  · filter_upwards [alB_mem a ha0] with n ⟨h1, hα⟩
    obtain ⟨e1, -⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    have : (0 : ℝ) < n := by
      rw [e1]
      exact pow_pos hw 8
    rw [V₀_eq]
    exact mul_pos this (Wf_pos hS₁ hα.1.le hα.2)
  · filter_upwards [alB_mem a ha0] with n ⟨h1, hα⟩
    obtain ⟨e1, -⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    rw [V₀_eq, e1]
    have := mul_le_mul_of_nonneg_left (Wf_le_one hS₁ hα.1.le (α := alB a n))
      (pow_nonneg hw.le 8)
    linarith
  · filter_upwards [alB_mem a ha0] with n ⟨h1, hα⟩
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    have hcap := capacity_le (x := alB a n * S₁) (mul_nonneg hα.1.le hS₁.le)
    have h8 := mul_le_mul_of_nonneg_left hcap (pow_nonneg hw.le 8)
    have e : w n ^ 8 * (alB a n * S₁ / 2) = (w n ^ 4 * a + w n ^ 3) * S₁ / 2 := by
      unfold alB
      linear_combination (S₁ / 2) * e3
    rw [e] at h8
    have q : w n ^ 3 ≤ w n ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have q' := mul_le_mul_of_nonneg_right q (by positivity : (0 : ℝ) ≤ S₁ / 2)
    rw [e1]
    show (capacity S₁ - capacity S₂) * w n ^ 8 - (a * S₁ / 2 + S₁ / 2 + L₂) * w n ^ 4 - c₀ -
        w n ≤ w n ^ 8 * (capacity S₁ - capacity (alB a n * S₁)) -
          (w n ^ 8 * capacity S₂ + w n ^ 4 * L₂ + c₀ + w n)
    linarith

theorem B_lim2 {S₂ : ℝ} (hS₂ : 0 < S₂) (a L₂ c₀ ε : ℝ) (ha0 : 0 ≤ a)
    (hℓ : Phi ((L₂ + a * S₂ / 2) / √(dispersion S₂)) ≤ ε) :
    LS (fun n => Phi ((n * capacity S₂ + w n ^ 4 * L₂ + c₀ + w n - n * C₂ S₂ (alB a n)) /
      √(n * V₂ S₂ (alB a n)))) ε := by
  refine Phi_limit _ (fun n => (L₂ + (a + iw n) * S₂ / 2 + (c₀ * iw n ^ 4 + iw n ^ 3)) /
    √(V₂ S₂ (alB a n))) _ ε ?_ ?_ hℓ
  · filter_upwards [alB_mem a ha0] with n ⟨h1, hα⟩
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    have hV : 0 < V₂ S₂ (alB a n) := by
      rw [V₂_eq]
      exact Wf_pos hS₂ hα.1.le hα.2
    rw [sqrt_n_mul]
    refine lim_arg (pow_pos hw 4) (Real.sqrt_pos.2 hV) ?_
    rw [C₂_eq hS₂ hα.1.le, e1]
    have hcap := capacity_le (x := alB a n * S₂) (mul_nonneg hα.1.le hS₂.le)
    have h8 := mul_le_mul_of_nonneg_left hcap (pow_nonneg hw.le 8)
    have e : w n ^ 8 * (alB a n * S₂ / 2) = w n ^ 4 * ((a + iw n) * S₂ / 2) := by
      unfold alB
      linear_combination (S₂ / 2) * e3 - (S₂ / 2) * e5
    have es : w n ^ 4 * (c₀ * iw n ^ 4 + iw n ^ 3) = c₀ + w n := by
      linear_combination c₀ * e6 + e7
    rw [e] at h8
    linarith
  · have hnum : Tendsto (fun n => L₂ + (a + iw n) * S₂ / 2 + (c₀ * iw n ^ 4 + iw n ^ 3)) atTop
        (𝓝 (L₂ + (a + 0) * S₂ / 2 + 0)) :=
      (tendsto_const_nhds.add (((tendsto_const_nhds.add iw_tendsto).mul_const S₂).div_const 2)).add
        (tendsto_small c₀)
    have hden : Tendsto (fun n => √(V₂ S₂ (alB a n))) atTop (𝓝 (√(V₂ S₂ 0))) :=
      (Real.continuous_sqrt.continuousAt.comp (V₂_contAt S₂ 0 hS₂ le_rfl)).tendsto.comp
        (alB_tendsto a)
    have hV0 : V₂ S₂ 0 = dispersion S₂ := by
      simp [V₂, dispersion, crossDispersion]
    rw [hV0] at hden
    have := hnum.div hden (Real.sqrt_pos.2 (dispersion_pos hS₂)).ne'
    rw [add_zero, add_zero] at this
    exact this

theorem partB {S₁ S₂ K c B : ℝ} {n₀ : ℕ} (hS₂ : 0 < S₂) (hS : S₂ < S₁) {ρ ε : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (H3 : FBL S₁ S₂ K c n₀) (h3 : 3 ≤ n₀) (hc : 0 < c) (hB : SBE S₁ S₂ B) (L : ℝ × ℝ)
    (hL : max L.1 0 + S₁ / S₂ * L.2 ≤ S₁ / S₂ * √(dispersion S₂) * PhiInv ε) :
    AugAchievable S₁ S₂ ρ ε (0, capacity S₂) L := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  obtain ⟨Lp, hLp⟩ : ∃ Lp, Lp = max L.1 0 := ⟨_, rfl⟩
  have hLp0 : 0 ≤ Lp := hLp ▸ le_max_right _ _
  have hLp1 : L.1 ≤ Lp := hLp ▸ le_max_left _ _
  rw [← hLp] at hL
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * Lp / S₁ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  have haS : a * S₁ = 2 * Lp := by
    rw [ha]
    field_simp
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = Real.log 2 + Real.log K := ⟨_, rfl⟩
  have hsd : 0 < √(dispersion S₂) := Real.sqrt_pos.2 (dispersion_pos hS₂)
  have hℓ : Phi ((L.2 + a * S₂ / 2) / √(dispersion S₂)) ≤ ε := by
    have h1 : (L.2 + a * S₂ / 2) / √(dispersion S₂) ≤ PhiInv ε := by
      rw [div_le_iff₀ hsd]
      have := mul_le_mul_of_nonneg_left hL (div_pos hS₂ hS₁).le
      have e1 : S₂ / S₁ * (Lp + S₁ / S₂ * L.2) = a * S₂ / 2 + L.2 := by
        rw [ha]
        field_simp
      have e2 : S₂ / S₁ * (S₁ / S₂ * √(dispersion S₂) * PhiInv ε) =
          PhiInv ε * √(dispersion S₂) := by
        field_simp
      linarith
    calc Phi ((L.2 + a * S₂ / 2) / √(dispersion S₂)) ≤ Phi (PhiInv ε) := Phi_mono h1
      _ = ε := Phi_PhiInv hε
  refine assemble (fun n => w n ^ 4 * Lp) (fun n => n * capacity S₂ + w n ^ 4 * L.2)
    (fun n =>
      Phi ((w n ^ 4 * Lp + c₀ + w n - n * C₁ S₁ (alB a n)) / √(n * V₁ S₁ (alB a n)))
      + Phi ((n * capacity S₂ + w n ^ 4 * L.2 + c₀ + w n - n * C₂ S₂ (alB a n)) /
          √(n * V₂ S₂ (alB a n)))
      + Phi ((n * capacity S₂ + w n ^ 4 * L.2 + c₀ + w n - n * C₀ S₁ (alB a n)) /
          √(n * V₀ S₁ (alB a n)))
      + 3 * (B / √(n : ℝ)) + 3 * Real.exp (-w n) + Real.exp (-(c * n))) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop n₀, alB_mem a ha0,
      ev_lin (capacity S₂) (-L.2) (capacity_pos hS₂)] with n hn ⟨h1, hα⟩ h2
    obtain ⟨e1, -⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    have hX₁ : 0 ≤ w n ^ 4 * Lp := by positivity
    have hX₂ : 0 ≤ n * capacity S₂ + w n ^ 4 * L.2 := by
      have q : w n ≤ w n ^ 4 := by
        simpa using pow_le_pow_right₀ h1 (show 1 ≤ 4 by norm_num)
      have hC := capacity_pos hS₂
      have h4 : 0 ≤ capacity S₂ * w n ^ 4 + L.2 := by
        have := mul_le_mul_of_nonneg_left q hC.le
        linarith
      have := mul_nonneg (pow_nonneg hw.le 4) h4
      rw [e1]
      linarith
    have := engineB H3 h3 hB hn hα hρ hX₁ hX₂ hw
    rw [← hc₀] at this
    exact this
  · have L1 := B_van1 hS₁ a Lp c₀ ha0 haS
    have L2 := B_lim2 hS₂ a L.2 c₀ ε ha0 hℓ
    have L0 := B_van0 hS₂ hS a L.2 c₀ ha0
    have L3 : LS (fun n : ℕ => 3 * (B / √(n : ℝ))) 0 :=
      LS.of_tendsto (by simpa using (tendsto_const_div_sqrt B).const_mul 3)
    have L4 := LS.of_tendsto tendsto_exp_neg_w
    have L5 := LS.of_tendsto (tendsto_exp_neg_lin hc)
    exact (((((L1.add L2).add L0).add L3).add L4).add L5).le (by linarith)
  · filter_upwards with n
    show (n : ℝ) * 0 + √(n : ℝ) * L.1 ≤ w n ^ 4 * Lp
    rw [w_pow4]
    have := mul_le_mul_of_nonneg_left hLp1 (Real.sqrt_nonneg (n : ℝ))
    linarith
  · filter_upwards with n
    show (n : ℝ) * capacity S₂ + √(n : ℝ) * L.2 ≤ n * capacity S₂ + w n ^ 4 * L.2
    rw [w_pow4]

/-! ### The corner point `(C(S₁), 0)` -/

/-- The power split `α_n = 1 - (a + n^{-1/8}) / √n` used at the corner `α = 1`. -/
noncomputable def alC (a : ℝ) (n : ℕ) : ℝ := 1 - alB a n

theorem alC_mem (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ n in atTop, 1 ≤ w n ∧ alC a n ∈ Ioo (0 : ℝ) 1 ∧ alB a n ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [alB_mem a ha] with n ⟨h1, h2⟩
  refine ⟨h1, ⟨?_, ?_⟩, h2⟩ <;> unfold alC <;> linarith [h2.1, h2.2]

theorem alC_tendsto (a : ℝ) : Tendsto (alC a) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (alB_tendsto a)
  rw [sub_zero] at h
  exact h

theorem sigma_le {S₁ S₂ : ℝ} (hS₂ : 0 < S₂) (hS : S₂ < S₁) :
    S₂ / (1 + S₂) ≤ S₁ / (1 + S₁) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Common estimate: a mean of order `(a w⁴ + w³) σ / 2` against a variance of order `w⁴`. -/
theorem C_van {S σ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (a Lp c₀ : ℝ) (ha0 : 0 ≤ a)
    (haσ : a * σ = 2 * Lp) (m : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, w n ^ 8 * (alB a n * σ / 2) ≤ m n) :
    LS (fun n => Phi ((w n ^ 4 * Lp + c₀ + w n - m n) / √(n * Wf S (alC a n)))) 0 := by
  refine van3 _ _ _ (σ / 2) (√(2 * (a + 1) * S)) c₀ (by positivity)
    (Real.sqrt_pos.2 (by positivity)) ?_ ?_ ?_
  · filter_upwards [alC_mem a ha0] with n ⟨h1, hα, _⟩
    obtain ⟨e1, -⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    have : (0 : ℝ) < n := by
      rw [e1]
      exact pow_pos hw 8
    exact mul_pos this (Wf_pos hS hα.1.le hα.2)
  · filter_upwards [alC_mem a ha0] with n ⟨h1, hα, hβ⟩
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    rw [Real.sq_sqrt (by positivity), e1]
    have hV := Wf_le hS hα.1.le hα.2.le
    have h8 := mul_le_mul_of_nonneg_left hV (pow_nonneg hw.le 8)
    have q : w n ^ 3 ≤ w n ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have e3' : w n ^ 8 * (2 * ((1 - alC a n) * S)) = 2 * ((w n ^ 4 * a + w n ^ 3) * S) := by
      unfold alC alB
      linear_combination (2 * S) * e3
    rw [e3'] at h8
    have := mul_le_mul_of_nonneg_right q hS.le
    linarith
  · filter_upwards [alC_mem a ha0, hm] with n ⟨h1, hα, hβ⟩ hmn
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := scale_ids h1 a
    have e : w n ^ 8 * (alB a n * σ / 2) = w n ^ 4 * Lp + w n ^ 3 * σ / 2 := by
      unfold alB
      linear_combination (σ / 2) * e3 + (w n ^ 4 / 2) * haσ
    rw [e] at hmn
    linarith

theorem C_van2 {S₂ : ℝ} (hS₂ : 0 < S₂) (a Lp c₀ : ℝ) (ha0 : 0 ≤ a)
    (haσ : a * (S₂ / (1 + S₂)) = 2 * Lp) :
    LS (fun n => Phi ((w n ^ 4 * Lp + c₀ + w n - n * C₂ S₂ (alC a n)) /
      √(n * V₂ S₂ (alC a n)))) 0 := by
  refine C_van hS₂ (by positivity) a Lp c₀ ha0 haσ _ ?_
  filter_upwards [alC_mem a ha0] with n ⟨h1, hα, hβ⟩
  obtain ⟨e1, -⟩ := scale_ids h1 a
  have hw : 0 < w n := by linarith
  rw [C₂_eq hS₂ hα.1.le, e1]
  have h := capDiff_ge hS₂ hα.1.le (α := alC a n)
  have e : (1 - alC a n) * (S₂ / (1 + S₂)) / 2 = alB a n * (S₂ / (1 + S₂)) / 2 := by
    unfold alC
    ring
  rw [e] at h
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hw.le 8)

theorem C_van0 {S₁ S₂ : ℝ} (hS₂ : 0 < S₂) (hS : S₂ < S₁) (a Lp c₀ : ℝ) (ha0 : 0 ≤ a)
    (haσ : a * (S₂ / (1 + S₂)) = 2 * Lp) :
    LS (fun n => Phi ((w n ^ 4 * Lp + c₀ + w n - n * C₀ S₁ (alC a n)) /
      √(n * V₀ S₁ (alC a n)))) 0 := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  refine C_van hS₁ (by positivity) a Lp c₀ ha0 haσ _ ?_
  filter_upwards [alC_mem a ha0] with n ⟨h1, hα, hβ⟩
  obtain ⟨e1, -⟩ := scale_ids h1 a
  have hw : 0 < w n := by linarith
  rw [e1]
  have h := capDiff_ge hS₁ hα.1.le (α := alC a n)
  have e : (1 - alC a n) * (S₁ / (1 + S₁)) / 2 = alB a n * (S₁ / (1 + S₁)) / 2 := by
    unfold alC
    ring
  rw [e] at h
  have hσ := mul_le_mul_of_nonneg_left (sigma_le hS₂ hS) hβ.1.le
  have h' : alB a n * (S₂ / (1 + S₂)) / 2 ≤ capacity S₁ - capacity (alC a n * S₁) := by
    linarith
  exact mul_le_mul_of_nonneg_left h' (pow_nonneg hw.le 8)

theorem C_lim1 {S₁ : ℝ} (hS₁ : 0 < S₁) (a L₁ c₀ ε : ℝ) (ha0 : 0 ≤ a)
    (hℓ : Phi ((L₁ + a * S₁ / (2 * (1 + S₁))) / √(dispersion S₁)) ≤ ε) :
    LS (fun n => Phi ((n * capacity S₁ + w n ^ 4 * L₁ + c₀ + w n - n * C₁ S₁ (alC a n)) /
      √(n * V₁ S₁ (alC a n)))) ε := by
  refine Phi_limit _ (fun n => (L₁ + (a + iw n) * S₁ / (2 * (1 + alC a n * S₁)) +
    (c₀ * iw n ^ 4 + iw n ^ 3)) / √(V₁ S₁ (alC a n))) _ ε ?_ ?_ hℓ
  · filter_upwards [alC_mem a ha0] with n ⟨h1, hα, hβ⟩
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    have hV : 0 < V₁ S₁ (alC a n) := V₁_pos hS₁ hα.1
    rw [sqrt_n_mul]
    refine lim_arg (pow_pos hw 4) (Real.sqrt_pos.2 hV) ?_
    rw [e1]
    have hcd := capDiff_le hS₁ hα.1.le (α := alC a n)
    obtain ⟨R, hR⟩ : ∃ R, R = S₁ / (2 * (1 + alC a n * S₁)) := ⟨_, rfl⟩
    have e : (1 - alC a n) * S₁ / (2 * (1 + alC a n * S₁)) = alB a n * R := by
      rw [hR]
      unfold alC
      ring
    rw [e] at hcd
    have h8 := mul_le_mul_of_nonneg_left hcd (pow_nonneg hw.le 8)
    have e' : w n ^ 8 * (alB a n * R) = w n ^ 4 * ((a + iw n) * R) := by
      unfold alB
      linear_combination R * e3 - R * e5
    have es : w n ^ 4 * (c₀ * iw n ^ 4 + iw n ^ 3) = c₀ + w n := by
      linear_combination c₀ * e6 + e7
    have eR : (a + iw n) * S₁ / (2 * (1 + alC a n * S₁)) = (a + iw n) * R := by
      rw [hR]
      ring
    rw [eR]
    rw [e'] at h8
    show w n ^ 8 * capacity S₁ + w n ^ 4 * L₁ + c₀ + w n - w n ^ 8 * capacity (alC a n * S₁) ≤
      w n ^ 4 * (L₁ + (a + iw n) * R + (c₀ * iw n ^ 4 + iw n ^ 3))
    linarith
  · have hden0 : Tendsto (fun n => 2 * (1 + alC a n * S₁)) atTop (𝓝 (2 * (1 + 1 * S₁))) :=
      (tendsto_const_nhds.add ((alC_tendsto a).mul_const S₁)).const_mul 2
    have hmid : Tendsto (fun n => (a + iw n) * S₁ / (2 * (1 + alC a n * S₁))) atTop
        (𝓝 ((a + 0) * S₁ / (2 * (1 + 1 * S₁)))) :=
      ((tendsto_const_nhds.add iw_tendsto).mul_const S₁).div hden0 (by positivity)
    have hnum : Tendsto (fun n => L₁ + (a + iw n) * S₁ / (2 * (1 + alC a n * S₁)) +
        (c₀ * iw n ^ 4 + iw n ^ 3)) atTop
        (𝓝 (L₁ + (a + 0) * S₁ / (2 * (1 + 1 * S₁)) + 0)) :=
      (tendsto_const_nhds.add hmid).add (tendsto_small c₀)
    have hden : Tendsto (fun n => √(V₁ S₁ (alC a n))) atTop (𝓝 (√(V₁ S₁ 1))) :=
      (Real.continuous_sqrt.continuousAt.comp (V₁_contAt S₁ 1 hS₁ zero_le_one)).tendsto.comp
        (alC_tendsto a)
    have hV1 : V₁ S₁ 1 = dispersion S₁ := by
      unfold V₁
      rw [one_mul]
    rw [hV1] at hden
    have := hnum.div hden (Real.sqrt_pos.2 (dispersion_pos hS₁)).ne'
    rw [add_zero, add_zero, one_mul] at this
    exact this

theorem partC {S₁ S₂ K c B : ℝ} {n₀ : ℕ} (hS₂ : 0 < S₂) (hS : S₂ < S₁) {ρ ε : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (H3 : FBL S₁ S₂ K c n₀) (h3 : 3 ≤ n₀) (hc : 0 < c) (hB : SBE S₁ S₂ B) (L : ℝ × ℝ)
    (hL : L.1 + S₁ * (1 + S₂) / (S₂ * (1 + S₁)) * max L.2 0 ≤
      √(dispersion S₁) * PhiInv ε) :
    AugAchievable S₁ S₂ ρ ε (capacity S₁, 0) L := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  obtain ⟨Lp, hLp⟩ : ∃ Lp, Lp = max L.2 0 := ⟨_, rfl⟩
  have hLp0 : 0 ≤ Lp := hLp ▸ le_max_right _ _
  have hLp1 : L.2 ≤ Lp := hLp ▸ le_max_left _ _
  rw [← hLp] at hL
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (1 + S₂) * Lp / S₂ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  have haσ : a * (S₂ / (1 + S₂)) = 2 * Lp := by
    rw [ha]
    field_simp
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = Real.log 2 + Real.log K := ⟨_, rfl⟩
  have hsd : 0 < √(dispersion S₁) := Real.sqrt_pos.2 (dispersion_pos hS₁)
  have hℓ : Phi ((L.1 + a * S₁ / (2 * (1 + S₁))) / √(dispersion S₁)) ≤ ε := by
    have h1 : (L.1 + a * S₁ / (2 * (1 + S₁))) / √(dispersion S₁) ≤ PhiInv ε := by
      rw [div_le_iff₀ hsd]
      have e1 : a * S₁ / (2 * (1 + S₁)) = S₁ * (1 + S₂) / (S₂ * (1 + S₁)) * Lp := by
        rw [ha]
        field_simp
      rw [e1]
      linarith
    calc Phi ((L.1 + a * S₁ / (2 * (1 + S₁))) / √(dispersion S₁)) ≤ Phi (PhiInv ε) :=
        Phi_mono h1
      _ = ε := Phi_PhiInv hε
  refine assemble (fun n => n * capacity S₁ + w n ^ 4 * L.1) (fun n => w n ^ 4 * Lp)
    (fun n =>
      Phi ((n * capacity S₁ + w n ^ 4 * L.1 + c₀ + w n - n * C₁ S₁ (alC a n)) /
          √(n * V₁ S₁ (alC a n)))
      + Phi ((w n ^ 4 * Lp + c₀ + w n - n * C₂ S₂ (alC a n)) / √(n * V₂ S₂ (alC a n)))
      + Phi ((w n ^ 4 * Lp + c₀ + w n - n * C₀ S₁ (alC a n)) / √(n * V₀ S₁ (alC a n)))
      + 3 * (B / √(n : ℝ)) + 3 * Real.exp (-w n) + Real.exp (-(c * n))) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop n₀, alC_mem a ha0,
      ev_lin (capacity S₁) (-L.1) (capacity_pos hS₁)] with n hn ⟨h1, hα, _⟩ h2
    obtain ⟨e1, -⟩ := scale_ids h1 a
    have hw : 0 < w n := by linarith
    have hX₂ : 0 ≤ w n ^ 4 * Lp := by positivity
    have hX₁ : 0 ≤ n * capacity S₁ + w n ^ 4 * L.1 := by
      have q : w n ≤ w n ^ 4 := by
        simpa using pow_le_pow_right₀ h1 (show 1 ≤ 4 by norm_num)
      have hC := capacity_pos hS₁
      have h4 : 0 ≤ capacity S₁ * w n ^ 4 + L.1 := by
        have := mul_le_mul_of_nonneg_left q hC.le
        linarith
      have := mul_nonneg (pow_nonneg hw.le 4) h4
      rw [e1]
      linarith
    have := engineB H3 h3 hB hn hα hρ hX₁ hX₂ hw
    rw [← hc₀] at this
    exact this
  · have L1 := C_lim1 hS₁ a L.1 c₀ ε ha0 hℓ
    have L2 := C_van2 hS₂ a Lp c₀ ha0 haσ
    have L0 := C_van0 hS₂ hS a Lp c₀ ha0 haσ
    have L3 : LS (fun n : ℕ => 3 * (B / √(n : ℝ))) 0 :=
      LS.of_tendsto (by simpa using (tendsto_const_div_sqrt B).const_mul 3)
    have L4 := LS.of_tendsto tendsto_exp_neg_w
    have L5 := LS.of_tendsto (tendsto_exp_neg_lin hc)
    exact (((((L1.add L2).add L0).add L3).add L4).add L5).le (by linarith)
  · filter_upwards with n
    show (n : ℝ) * capacity S₁ + √(n : ℝ) * L.1 ≤ n * capacity S₁ + w n ^ 4 * L.1
    rw [w_pow4]
  · filter_upwards with n
    show (n : ℝ) * 0 + √(n : ℝ) * L.2 ≤ w n ^ 4 * Lp
    rw [w_pow4]
    have := mul_le_mul_of_nonneg_left hLp1 (Real.sqrt_nonneg (n : ℝ))
    linarith

/-! ### Interior points of the boundary -/

/-- The power split `α_n = α + β / √n` used in the interior. -/
noncomputable def alA (α β : ℝ) (n : ℕ) : ℝ := α + β * iw n ^ 4

theorem alA_tendsto (α β : ℝ) : Tendsto (alA α β) atTop (𝓝 α) := by
  have h := (tendsto_const_nhds (x := α)).add ((tendsto_iw_pow 4 (by norm_num)).const_mul β)
  rw [mul_zero, add_zero] at h
  exact h

theorem alA_mem {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    ∀ᶠ n in atTop, 1 ≤ w n ∧ alA α β n ∈ Ioo (0 : ℝ) 1 ∧
      alA α β n ∈ Icc (α / 2) ((1 + α) / 2) := by
  have ht := alA_tendsto α β
  filter_upwards [ev_w 1, ht (Ioo_mem_nhds (show α / 2 < α by linarith [hα.1])
    (show α < (1 + α) / 2 by linarith [hα.2]))] with n h1 h2
  have h2' : alA α β n ∈ Ioo (α / 2) ((1 + α) / 2) := h2
  exact ⟨h1, ⟨by linarith [h2'.1, hα.1], by linarith [h2'.2, hα.2]⟩, ⟨h2'.1.le, h2'.2.le⟩⟩

theorem xs_eq {n : ℕ} (h : 1 ≤ w n) (A B L c₀ : ℝ) :
    ((n : ℝ) * A - (n * B + w n ^ 4 * L + c₀ + w n)) / √(n : ℝ) =
      w n ^ 4 * (A - B) - L - (c₀ * iw n ^ 4 + iw n ^ 3) := by
  obtain ⟨e1, e2, -, -, -, e6, e7⟩ := scale_ids h 0
  have hw : 0 < w n := by linarith
  rw [e2, e1, div_eq_iff (pow_ne_zero 4 hw.ne')]
  linear_combination c₀ * e6 + e7

theorem xs_tendsto {f : ℝ → ℝ} {f' α : ℝ} (hf : HasDerivAt f f' α) (β L c₀ : ℝ) (g : ℕ → ℝ)
    (hg : ∀ᶠ n in atTop, g n = f (alA α β n)) (B : ℝ) (hB : B = f α) :
    Tendsto (fun n : ℕ => ((n : ℝ) * g n - (n * B + w n ^ 4 * L + c₀ + w n)) / √(n : ℝ)) atTop
      (𝓝 (β * f' - L)) := by
  have h := ((slope_lim hf β).sub_const L).sub (tendsto_small c₀)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [ev_w 1, hg] with n h1 h2
  rw [xs_eq h1, h2, hB]
  rfl

theorem hasDerivAt_C₁ {S α : ℝ} (hS : 0 < S) (hα : 0 ≤ α) :
    HasDerivAt (fun x : ℝ => capacity (x * S)) (S / (2 * (1 + α * S))) α := by
  have hpos : (0 : ℝ) < 1 + α * S := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 1 + x * S) S α := by
    simpa using ((hasDerivAt_id α).mul_const S).const_add 1
  have h2 := (h1.log hpos.ne').const_mul (1 / 2)
  have e : 1 / 2 * (S / (1 + α * S)) = S / (2 * (1 + α * S)) := by
    field_simp
  rw [e] at h2
  exact h2

theorem hasDerivAt_C₂ {S α : ℝ} (hS : 0 < S) (hα : 0 ≤ α) :
    HasDerivAt (fun x : ℝ => capacity S - capacity (x * S)) (-(S / (2 * (1 + α * S)))) α :=
  (hasDerivAt_C₁ hS hα).const_sub (capacity S)

theorem C₀_gt_C₂ {S₁ S₂ α : ℝ} (hS₂ : 0 < S₂) (hS : S₂ < S₁) (hα : α ∈ Ioo (0 : ℝ) 1) :
    C₂ S₂ α < C₀ S₁ α := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  rw [C₂_eq hS₂ hα.1.le, capDiff_eq hS₂ hα.1.le]
  unfold C₀
  rw [capDiff_eq hS₁ hα.1.le]
  have h1 : (0 : ℝ) < 1 + α * S₁ := by nlinarith [hα.1]
  have h2 : (0 : ℝ) < 1 + α * S₂ := by nlinarith [hα.1]
  have hlt : (1 + S₂) / (1 + α * S₂) < (1 + S₁) / (1 + α * S₁) := by
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith [mul_pos (sub_pos.2 hα.2) (sub_pos.2 hS)]
  have := Real.log_lt_log (div_pos (by linarith) h2) hlt
  linarith

theorem A_van0 {S₁ S₂ α : ℝ} (hS₂ : 0 < S₂) (hS : S₂ < S₁) (hα : α ∈ Ioo (0 : ℝ) 1)
    (β L₂ c₀ : ℝ) :
    LS (fun n => Phi ((n * C₂ S₂ α + w n ^ 4 * L₂ + c₀ + w n - n * C₀ S₁ (alA α β n)) /
      √(n * V₀ S₁ (alA α β n)))) 0 := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  have hgap := C₀_gt_C₂ hS₂ hS hα
  have hcont : ContinuousAt (C₀ S₁) α := by
    have h := (hasDerivAt_C₂ hS₁ hα.1.le).continuousAt
    exact h
  have hev : ∀ᶠ n in atTop, C₂ S₂ α + (C₀ S₁ α - C₂ S₂ α) / 2 < C₀ S₁ (alA α β n) :=
    (hcont.tendsto.comp (alA_tendsto α β)).eventually (lt_mem_nhds (by linarith))
  refine van8 _ _ _ ((C₀ S₁ α - C₂ S₂ α) / 2) L₂ c₀ (by linarith) ?_ ?_ ?_
  · filter_upwards [alA_mem hα β] with n ⟨h1, hm, _⟩
    obtain ⟨e1, -⟩ := scale_ids h1 0
    have hw : 0 < w n := by linarith
    have : (0 : ℝ) < n := by
      rw [e1]
      exact pow_pos hw 8
    rw [V₀_eq]
    exact mul_pos this (Wf_pos hS₁ hm.1.le hm.2)
  · filter_upwards [alA_mem hα β] with n ⟨h1, hm, _⟩
    obtain ⟨e1, -⟩ := scale_ids h1 0
    have hw : 0 < w n := by linarith
    rw [V₀_eq, e1]
    have := mul_le_mul_of_nonneg_left (Wf_le_one hS₁ hm.1.le (α := alA α β n))
      (pow_nonneg hw.le 8)
    linarith
  · filter_upwards [alA_mem hα β, hev] with n ⟨h1, hm, _⟩ hlt
    obtain ⟨e1, -⟩ := scale_ids h1 0
    have hw : 0 < w n := by linarith
    have := mul_le_mul_of_nonneg_left hlt.le (pow_nonneg hw.le 8)
    rw [e1]
    linarith

theorem A_psi {S₁ S₂ ρ α ε : ℝ} (hS₂ : 0 < S₂) (hS : S₂ < S₁) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (β c₀ : ℝ) (L : ℝ × ℝ)
    (hL : 1 - ε ≤ Psi S₁ S₂ α ρ (β * S₁ / (2 * (1 + α * S₁)) - L.1)
      (-(β * S₂ / (2 * (1 + α * S₂))) - L.2)) :
    LS (fun n => -Psi S₁ S₂ (alA α β n) ρ
        ((n * C₁ S₁ (alA α β n) - (n * C₁ S₁ α + w n ^ 4 * L.1 + c₀ + w n)) / √(n : ℝ))
        ((n * C₂ S₂ (alA α β n) - (n * C₂ S₂ α + w n ^ 4 * L.2 + c₀ + w n)) / √(n : ℝ)))
      (-(1 - ε)) := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  have hx := xs_tendsto (hasDerivAt_C₁ hS₁ hα.1.le) β L.1 c₀ (fun n => C₁ S₁ (alA α β n))
    (Eventually.of_forall fun n => rfl) (C₁ S₁ α) rfl
  have hy := xs_tendsto (hasDerivAt_C₂ hS₂ hα.1.le) β L.2 c₀ (fun n => C₂ S₂ (alA α β n))
    (by
      filter_upwards [alA_mem hα β] with n ⟨_, hm, _⟩
      exact C₂_eq hS₂ hm.1.le) (C₂ S₂ α) (C₂_eq hS₂ hα.1.le)
  have h := Psi_lsc hS₂ hS hρ hα (alA α β) _ _ _ _ (alA_tendsto α β) hx hy
  refine h.le (neg_le_neg ?_)
  have ex : β * (S₁ / (2 * (1 + α * S₁))) - L.1 = β * S₁ / (2 * (1 + α * S₁)) - L.1 := by ring
  have ey : β * -(S₂ / (2 * (1 + α * S₂))) - L.2 = -(β * S₂ / (2 * (1 + α * S₂))) - L.2 := by
    ring
  rw [ex, ey]
  exact hL

theorem partA {S₁ S₂ K c B : ℝ} {n₀ : ℕ} (hS₂ : 0 < S₂) (hS : S₂ < S₁) {ρ ε : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (H3 : FBL S₁ S₂ K c n₀) (h3 : 3 ≤ n₀) (hc : 0 < c) (hB : SBE S₁ S₂ B)
    (hbiv : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → ∃ B', BBE S₁ S₂ a b B')
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (L : ℝ × ℝ)
    (hL : ∃ β : ℝ, 1 - ε ≤ Psi S₁ S₂ α ρ (β * S₁ / (2 * (1 + α * S₁)) - L.1)
      (-(β * S₂ / (2 * (1 + α * S₂))) - L.2)) :
    AugAchievable S₁ S₂ ρ ε (C₁ S₁ α, C₂ S₂ α) L := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  obtain ⟨β, hβ⟩ := hL
  obtain ⟨B', hB'⟩ := hbiv (α / 2) ((1 + α) / 2) (by linarith [hα.1]) (by linarith [hα.1, hα.2])
    (by linarith [hα.2])
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = Real.log 2 + Real.log K := ⟨_, rfl⟩
  have hC₁ : 0 < C₁ S₁ α := capacity_pos (mul_pos hα.1 hS₁)
  have hC₂ : 0 < C₂ S₂ α := by
    refine capacity_pos (div_pos (mul_pos (by linarith [hα.2]) hS₂) ?_)
    nlinarith [hα.1]
  have nonneg : ∀ (C Lx : ℝ) (n : ℕ), 1 ≤ w n → -Lx ≤ C * w n → 0 < C →
      0 ≤ (n : ℝ) * C + w n ^ 4 * Lx := by
    intro C Lx n h1 h2 hC
    obtain ⟨e1, -⟩ := scale_ids h1 0
    have hw : 0 < w n := by linarith
    have q : w n ≤ w n ^ 4 := by
      simpa using pow_le_pow_right₀ h1 (show 1 ≤ 4 by norm_num)
    have h4 : 0 ≤ C * w n ^ 4 + Lx := by
      have := mul_le_mul_of_nonneg_left q hC.le
      linarith
    have := mul_nonneg (pow_nonneg hw.le 4) h4
    rw [e1]
    linarith
  refine assemble (fun n => n * C₁ S₁ α + w n ^ 4 * L.1) (fun n => n * C₂ S₂ α + w n ^ 4 * L.2)
    (fun n =>
      1 + -Psi S₁ S₂ (alA α β n) ρ
          ((n * C₁ S₁ (alA α β n) - (n * C₁ S₁ α + w n ^ 4 * L.1 + c₀ + w n)) / √(n : ℝ))
          ((n * C₂ S₂ (alA α β n) - (n * C₂ S₂ α + w n ^ 4 * L.2 + c₀ + w n)) / √(n : ℝ))
      + B' / √(n : ℝ)
      + Phi ((n * C₂ S₂ α + w n ^ 4 * L.2 + c₀ + w n - n * C₀ S₁ (alA α β n)) /
          √(n * V₀ S₁ (alA α β n)))
      + B / √(n : ℝ) + 3 * Real.exp (-w n) + Real.exp (-(c * n))) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop n₀, alA_mem hα β, ev_lin (C₁ S₁ α) (-L.1) hC₁,
      ev_lin (C₂ S₂ α) (-L.2) hC₂] with n hn ⟨h1, hm, hm'⟩ h2 h2'
    have hw : 0 < w n := by linarith
    have := engineC H3 h3 hB hB' hn hm hm' hρ (nonneg _ _ n h1 h2 hC₁) (nonneg _ _ n h1 h2' hC₂)
      hw
    rw [← hc₀] at this
    exact this
  · have L1 : LS (fun _ : ℕ => (1 : ℝ)) 1 := LS.of_tendsto tendsto_const_nhds
    have Lp := A_psi hS₂ hS hρ hα β c₀ L hβ
    have LB' := LS.of_tendsto (tendsto_const_div_sqrt B')
    have L0 := A_van0 hS₂ hS hα β L.2 c₀
    have LB := LS.of_tendsto (tendsto_const_div_sqrt B)
    have L4 := LS.of_tendsto tendsto_exp_neg_w
    have L5 := LS.of_tendsto (tendsto_exp_neg_lin hc)
    exact ((((((L1.add Lp).add LB').add L0).add LB).add L4).add L5).le (by linarith)
  · filter_upwards with n
    show (n : ℝ) * C₁ S₁ α + √(n : ℝ) * L.1 ≤ n * C₁ S₁ α + w n ^ 4 * L.1
    rw [w_pow4]
  · filter_upwards with n
    show (n : ℝ) * C₂ S₂ α + √(n : ℝ) * L.2 ≤ n * C₂ S₂ α + w n ^ 4 * L.2
    rw [w_pow4]

end P5

end GaussianBCSecondOrder

open GaussianBCSecondOrder GaussianBCSecondOrder.P5

theorem solution (S₁ S₂ ρ ε : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ L : ℝ × ℝ,
      (∃ β : ℝ, 1 - ε ≤
          Psi S₁ S₂ α ρ (β * S₁ / (2 * (1 + α * S₁)) - L.1)
            (-(β * S₂ / (2 * (1 + α * S₂))) - L.2)) →
        AugAchievable S₁ S₂ ρ ε (C₁ S₁ α, C₂ S₂ α) L) ∧
    (∀ L : ℝ × ℝ,
      max L.1 0 + S₁ / S₂ * L.2 ≤ S₁ / S₂ * Real.sqrt (dispersion S₂) * PhiInv ε →
        AugAchievable S₁ S₂ ρ ε (0, capacity S₂) L) ∧
    (∀ L : ℝ × ℝ,
      L.1 + S₁ * (1 + S₂) / (S₂ * (1 + S₁)) * max L.2 0 ≤
          Real.sqrt (dispersion S₁) * PhiInv ε →
        AugAchievable S₁ S₂ ρ ε (capacity S₁, 0) L) := by
  obtain ⟨K, c, n₀, -, hc, h3, H3⟩ := finite_blocklength_bound S₁ S₂ hS₂ hS
  obtain ⟨-, ⟨B, hB⟩, hbiv⟩ := moments_normal_approximation S₁ S₂ hS₂ hS
  exact ⟨fun α hα L hL => partA hS₂ hS hρ H3 h3 hc hB hbiv hα L hL,
    fun L hL => partB hS₂ hS hρ hε H3 h3 hc hB L hL,
    fun L hL => partC hS₂ hS hρ hε H3 h3 hc hB L hL⟩
