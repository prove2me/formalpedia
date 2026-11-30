-- Prove2me | solution 1 for HunterPDE.Semilinear.duhamel_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:53:52.498193+00:00
-- url     : https://prove2.me/submissions/aa86bfd4-bef5-4d01-800f-e5909ca87208

import Mathlib
import Definitions.hex_3d.hex_f0.Def_HunterPDE_Semilinear_SobolevHs
import Definitions.hex_05.hex_17.Def_HunterPDE_Semilinear_HeatSemigroup
import Definitions.hex_29.hex_c6.Def_HunterPDE_Semilinear_MildSolution

/-! ## Part: Basic -/
section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace HunterPDE.Semilinear

/-- the Fourier weight in Mathlib's normalization -/
noncomputable def wt (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ := 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2

lemma wt_pos (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : 0 < wt n ξ := by
  unfold wt; positivity

lemma one_le_wt (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : 1 ≤ wt n ξ := by
  unfold wt; have := sq_nonneg ‖ξ‖; nlinarith [Real.pi_pos]

lemma continuous_wt (n : ℕ) : Continuous (wt n) := by
  unfold wt; fun_prop

lemma lintegral_comp_inv_two_pi_smul (n : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ k, φ ((2 * Real.pi)⁻¹ • k) = ENNReal.ofReal ((2 * Real.pi) ^ n) * ∫⁻ ξ, φ ξ := by
  have hr : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  rw [← lintegral_map hφ (by fun_prop), Measure.map_addHaar_smul _ hr, lintegral_smul_measure]
  congr 1
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [inv_pow, abs_of_pos (by positivity), inv_inv]

theorem hsNorm_eq_lintegral (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : MemLp f 2 volume) :
    hsNorm n s f = (∫⁻ ξ, ENNReal.ofReal (wt n ξ ^ s) *
      ‖Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ (hf.toLp f) ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [hsNorm, dif_pos hf]
  congr 1
  set G := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ (hf.toLp f)
  have hGm : Measurable (G : EuclideanSpace ℝ (Fin n) → ℂ) := (Lp.stronglyMeasurable G).measurable
  set φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun ξ => ENNReal.ofReal (wt n ξ ^ s) * ‖G ξ‖ₑ ^ 2
  have hφm : Measurable φ := by
    exact (ENNReal.measurable_ofReal.comp ((continuous_wt n).measurable.pow_const s)).mul
      (hGm.enorm.pow_const 2)
  have key : ∀ k : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal ((1 + ‖k‖ ^ 2) ^ s) * ‖fourierL2 n (hf.toLp f) k‖ₑ ^ 2 =
        ENNReal.ofReal ((((2 * Real.pi) ^ n)⁻¹) ^ 2) * φ ((2 * Real.pi)⁻¹ • k) := by
    intro k
    simp only [fourierL2, φ, G]
    rw [enorm_mul, mul_pow]
    have h1 : wt n ((2 * Real.pi)⁻¹ • k) = 1 + ‖k‖ ^ 2 := by
      simp only [wt, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos]
      field_simp
      ring
    rw [h1]
    have h2 : ‖((((2 * Real.pi) ^ n)⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 =
        ENNReal.ofReal ((((2 * Real.pi) ^ n)⁻¹) ^ 2) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← ENNReal.ofReal_pow (by positivity)]
    rw [h2]
    ring
  simp_rw [key]
  rw [lintegral_const_mul, lintegral_comp_inv_two_pi_smul n φ hφm]
  swap
  · exact hφm.comp (measurable_const_smul _)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have : (2 * Real.pi) ^ n * (((2 * Real.pi) ^ n)⁻¹) ^ 2 * (2 * Real.pi) ^ n = 1 := by
    have : (2 * Real.pi) ^ n ≠ 0 := by positivity
    field_simp
  rw [this, ENNReal.ofReal_one, one_mul]


lemma enorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

/-- shorthand for Mathlib's L² Fourier transform on ℝⁿ -/
noncomputable abbrev FT (n : ℕ) := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ

/-- weighted Fourier transform `w^{s/2} 𝓕F` -/
noncomputable def wF (n : ℕ) (s : ℝ) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((wt n ξ ^ (s / 2) : ℝ) : ℂ) * FT n F ξ

lemma eLpNorm_two_eq (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    eLpNorm g 2 volume = (∫⁻ ξ, ‖g ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp

theorem hsNorm_eq_eLpNorm (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : MemLp f 2 volume) :
    hsNorm n s f = eLpNorm (wF n s (hf.toLp f)) 2 volume := by
  rw [hsNorm_eq_lintegral n s f hf, eLpNorm_two_eq]
  congr 1
  apply lintegral_congr
  intro ξ
  simp only [wF]
  rw [enorm_mul, mul_pow, enorm_ofReal_of_nonneg (by have := wt_pos n ξ; positivity),
    ← ENNReal.ofReal_pow (by have := wt_pos n ξ; positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (wt_pos n ξ).le]
  norm_num

lemma hsNorm_of_not_memLp (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : ¬ MemLp f 2 volume) : hsNorm n s f = ⊤ := by
  rw [hsNorm, dif_neg hf]

lemma hsNorm_congr_ae (n : ℕ) (s : ℝ) {f g : EuclideanSpace ℝ (Fin n) → ℂ} (h : f =ᵐ[volume] g) :
    hsNorm n s f = hsNorm n s g := by
  by_cases hf : MemLp f 2 volume
  · have hg : MemLp g 2 volume := hf.ae_eq h
    rw [hsNorm_eq_eLpNorm n s f hf, hsNorm_eq_eLpNorm n s g hg]
    have : hf.toLp f = hg.toLp g := (MemLp.toLp_eq_toLp_iff hf hg).2 h
    rw [this]
  · have hg : ¬ MemLp g 2 volume := fun hg => hf (hg.ae_eq h.symm)
    rw [hsNorm_of_not_memLp n s f hf, hsNorm_of_not_memLp n s g hg]

/-- Plancherel: `‖𝓕F‖₂ = ‖F‖₂` at the level of `eLpNorm`. -/
lemma eLpNorm_FT (n : ℕ) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    eLpNorm (FT n F) 2 volume = eLpNorm F 2 volume := by
  have h1 := Lp.enorm_def (FT n F)
  have h2 := Lp.enorm_def F
  rw [← h1, ← h2]
  simp only [enorm_eq_nnnorm]
  congr 1
  ext
  simp

lemma eLpNorm_le_hsNorm (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    eLpNorm f 2 volume ≤ hsNorm n s f := by
  by_cases hf : MemLp f 2 volume
  · rw [hsNorm_eq_eLpNorm n s f hf]
    have : eLpNorm f 2 volume = eLpNorm (FT n (hf.toLp f)) 2 volume := by
      rw [eLpNorm_FT]; exact (eLpNorm_congr_ae hf.coeFn_toLp).symm
    rw [this]
    apply eLpNorm_mono
    intro ξ
    simp only [wF, norm_mul, Complex.norm_real]
    have h1 : 1 ≤ ‖wt n ξ ^ (s / 2)‖ := by
      rw [Real.norm_of_nonneg (by have := wt_pos n ξ; positivity)]
      exact Real.one_le_rpow (one_le_wt n ξ) (by linarith)
    nlinarith [norm_nonneg (FT n (hf.toLp f) ξ)]
  · rw [hsNorm_of_not_memLp n s f hf]; exact le_top

lemma wF_add (n : ℕ) (s : ℝ) (F G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    wF n s (F + G) =ᵐ[volume] wF n s F + wF n s G := by
  have : (FT n (F + G) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] FT n F + FT n G := by
    rw [map_add]; exact Lp.coeFn_add _ _
  filter_upwards [this] with ξ hξ
  simp only [wF, Pi.add_apply, hξ, mul_add]

lemma wF_sub (n : ℕ) (s : ℝ) (F G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    wF n s (F - G) =ᵐ[volume] wF n s F - wF n s G := by
  have : (FT n (F - G) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] FT n F - FT n G := by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  filter_upwards [this] with ξ hξ
  simp only [wF, Pi.sub_apply, hξ, mul_sub]

lemma aestronglyMeasurable_wF (n : ℕ) (s : ℝ)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable (wF n s F) volume := by
  apply AEStronglyMeasurable.mul
  · exact (Complex.continuous_ofReal.comp ((continuous_wt n).rpow_const
      (fun ξ => Or.inl (wt_pos n ξ).ne'))).aestronglyMeasurable
  · exact (Lp.aestronglyMeasurable _)

lemma hsNorm_add_le (n : ℕ) (s : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℂ) :
    hsNorm n s (f + g) ≤ hsNorm n s f + hsNorm n s g := by
  by_cases hf : MemLp f 2 volume
  · by_cases hg : MemLp g 2 volume
    · have hfg := hf.add hg
      rw [hsNorm_eq_eLpNorm n s f hf, hsNorm_eq_eLpNorm n s g hg, hsNorm_eq_eLpNorm n s _ hfg]
      have : hfg.toLp (f + g) = hf.toLp f + hg.toLp g := MemLp.toLp_add hf hg
      rw [this, eLpNorm_congr_ae (wF_add n s _ _)]
      exact eLpNorm_add_le (aestronglyMeasurable_wF n s _) (aestronglyMeasurable_wF n s _)
        (by norm_num)
    · rw [hsNorm_of_not_memLp n s g hg]; simp
  · rw [hsNorm_of_not_memLp n s f hf]; simp

lemma hsNorm_neg (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    hsNorm n s (-f) = hsNorm n s f := by
  by_cases hf : MemLp f 2 volume
  · have hf' := hf.neg
    rw [hsNorm_eq_eLpNorm n s f hf, hsNorm_eq_eLpNorm n s _ hf']
    have : hf'.toLp (-f) = - hf.toLp f := MemLp.toLp_neg hf
    rw [this, ← eLpNorm_neg (wF n s (hf.toLp f))]
    apply eLpNorm_congr_ae
    have h0 : (FT n (- hf.toLp f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] - FT n (hf.toLp f) := by
      rw [map_neg]; exact Lp.coeFn_neg _
    filter_upwards [h0] with ξ hξ
    simp only [wF, Pi.neg_apply, hξ, mul_neg]
  · have hf' : ¬ MemLp (-f) 2 volume := fun h => hf (by simpa using h.neg)
    rw [hsNorm_of_not_memLp n s f hf, hsNorm_of_not_memLp n s _ hf']

lemma hsNorm_sub_le (n : ℕ) (s : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℂ) :
    hsNorm n s (f - g) ≤ hsNorm n s f + hsNorm n s g := by
  rw [sub_eq_add_neg]
  exact (hsNorm_add_le n s f (-g)).trans (by rw [hsNorm_neg])

lemma hsNormReal_eq (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    hsNormReal n s f = hsNorm n s (fun x => (f x : ℂ)) := rfl

lemma hsNormReal_add_le (n : ℕ) (s : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    hsNormReal n s (f + g) ≤ hsNormReal n s f + hsNormReal n s g := by
  simp only [hsNormReal]
  have : (fun x => ((f + g) x : ℂ)) = (fun x => (f x : ℂ)) + (fun x => (g x : ℂ)) := by
    ext x; simp
  rw [this]; exact hsNorm_add_le n s _ _

lemma hsNormReal_sub_le (n : ℕ) (s : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    hsNormReal n s (f - g) ≤ hsNormReal n s f + hsNormReal n s g := by
  simp only [hsNormReal]
  have : (fun x => ((f - g) x : ℂ)) = (fun x => (f x : ℂ)) - (fun x => (g x : ℂ)) := by
    ext x; simp
  rw [this]; exact hsNorm_sub_le n s _ _

lemma hsNormReal_neg (n : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    hsNormReal n s (-f) = hsNormReal n s f := by
  simp only [hsNormReal]
  have : (fun x => ((-f) x : ℂ)) = - (fun x => (f x : ℂ)) := by ext x; simp
  rw [this, hsNorm_neg]

end HunterPDE.Semilinear

end

/-! ## Part: Fourier -/
section

open MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform ContDiff

namespace HunterPDE.Semilinear

variable {n : ℕ}

/-- testing an L2 function against a smooth compactly supported function is evaluating the
associated tempered distribution -/
lemma integral_smul_Lp_eq (K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g))
    (hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g)) :
    ∫ x, g x • K x = (K : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (hg₁.toSchwartzMap hg₂) := by
  rw [Lp.toTemperedDistribution_apply]
  rfl

lemma continuous_fourierInv_of_integrable {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h1 : Integrable φ) : Continuous (𝓕⁻ φ) := by
  rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 h1)]
  exact BoundedContinuousFunction.continuous _

lemma continuous_fourier_of_integrable {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h1 : Integrable φ) : Continuous (𝓕 φ) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.2 h1)]
  exact BoundedContinuousFunction.continuous _

/-- multiplication formula for the inverse Fourier transform -/
lemma integral_fourierInv_smul_eq_of_integrable (ψ φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (hψ : Integrable ψ) (hφ : Integrable φ) :
    ∫ ξ, 𝓕⁻ ψ ξ • φ ξ = ∫ x, ψ x • 𝓕⁻ φ x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ (EuclideanSpace ℝ (Fin n)))
    (e := Real.fourierChar) (μ := volume) (ν := volume) Real.continuous_fourierChar
    (by exact continuous_inner.neg) hψ hφ
  have h2 : (-innerₗ (EuclideanSpace ℝ (Fin n))).flip = -innerₗ _ := by
    ext x y; simp [real_inner_comm]
  rw [h2] at this
  exact this

lemma integral_fourier_smul_eq_of_integrable (ψ φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (hψ : Integrable ψ) (hφ : Integrable φ) :
    ∫ ξ, 𝓕 ψ ξ • φ ξ = ∫ x, ψ x • 𝓕 φ x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (EuclideanSpace ℝ (Fin n)))
    (e := Real.fourierChar) (μ := volume) (ν := volume) Real.continuous_fourierChar
    (by exact continuous_inner) hψ hφ
  have h2 : (innerₗ (EuclideanSpace ℝ (Fin n))).flip = innerₗ _ := by
    ext x y; simp [real_inner_comm]
  rw [h2] at this
  exact this

/-- The L² inverse Fourier transform of an `L¹ ∩ L²` function is given by the integral. -/
theorem FT_symm_toLp_ae (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h1 : Integrable φ)
    (h2 : MemLp φ 2 volume) :
    ((FT n).symm (h2.toLp φ) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 𝓕⁻ φ := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (continuous_fourierInv_of_integrable h1).locallyIntegrable
  intro g hg hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set ψ := hg₁.toSchwartzMap hg₂
  rw [integral_smul_Lp_eq _ g hg₁ hg₂]
  have e1 : ((FT n).symm (h2.toLp φ) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      𝓕⁻ ((h2.toLp φ : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [Lp.fourierInv_toTemperedDistribution_eq]; rfl
  rw [e1, TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
  have e2 : ∫ x, (𝓕⁻ ψ) x • (h2.toLp φ : EuclideanSpace ℝ (Fin n) → ℂ) x =
      ∫ x, (𝓕⁻ (ψ : EuclideanSpace ℝ (Fin n) → ℂ)) x • φ x := by
    rw [SchwartzMap.fourierInv_coe]
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  rw [e2, integral_fourierInv_smul_eq_of_integrable _ _ ψ.integrable h1]
  rfl

theorem FT_toLp_ae (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h1 : Integrable φ)
    (h2 : MemLp φ 2 volume) :
    (FT n (h2.toLp φ) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 𝓕 φ := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (continuous_fourier_of_integrable h1).locallyIntegrable
  intro g hg hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set ψ := hg₁.toSchwartzMap hg₂
  rw [integral_smul_Lp_eq _ g hg₁ hg₂]
  have e1 : (FT n (h2.toLp φ) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      𝓕 ((h2.toLp φ : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]; rfl
  rw [e1, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  have e2 : ∫ x, (𝓕 ψ) x • (h2.toLp φ : EuclideanSpace ℝ (Fin n) → ℂ) x =
      ∫ x, (𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ)) x • φ x := by
    rw [SchwartzMap.fourier_coe]
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  rw [e2, integral_fourier_smul_eq_of_integrable _ _ ψ.integrable h1]
  rfl

end HunterPDE.Semilinear

end

/-! ## Part: Embed -/
section

open MeasureTheory SchwartzMap Filter
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

/-- `w^{-s/2}` as a complex function -/
noncomputable def wneg (n : ℕ) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((wt n ξ ^ (-s / 2) : ℝ) : ℂ)

lemma continuous_wneg (s : ℝ) : Continuous (wneg n s) := by
  unfold wneg
  exact Complex.continuous_ofReal.comp ((continuous_wt n).rpow_const
      (fun ξ => Or.inl (wt_pos n ξ).ne'))

lemma memLp_wneg {s : ℝ} (hs : (n : ℝ) / 2 < s) : MemLp (wneg n s) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_wneg s).aestronglyMeasurable]
  have hint := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin n))
    (μ := volume) (r := 2 * s) (by simp; linarith)
  refine hint.mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact ((continuous_wneg s).norm.pow 2).aestronglyMeasurable
  · have hw := wt_pos n ξ
    simp only [wneg, Complex.norm_real, norm_pow, norm_norm]
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hw.le]
    have h1 : 1 + ‖ξ‖ ^ 2 ≤ wt n ξ := by
      unfold wt
      have : (1:ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg ‖ξ‖]
    have : -(2 * s) / 2 = -s / 2 * ((2 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    have hs0 : 0 < s := by
      have : (0 : ℝ) ≤ n / 2 := by positivity
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by nlinarith)

lemma FT_eq_wneg_mul_wF (s : ℝ) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (FT n F : EuclideanSpace ℝ (Fin n) → ℂ) = wneg n s • wF n s F := by
  ext ξ
  show _ = wneg n s ξ * wF n s F ξ
  unfold wneg wF
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (wt_pos n ξ),
    show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- The Fourier transform of an `Hˢ` function, `s > n/2`, is integrable. -/
lemma integrable_FT_of_hsNorm {s : ℝ} (hs : (n : ℝ) / 2 < s) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : MemLp f 2 volume) (hfin : hsNorm n s f < ⊤) :
    Integrable (FT n (hf.toLp f)) volume ∧
      eLpNorm (FT n (hf.toLp f)) 1 volume ≤ eLpNorm (wneg n s) 2 volume * hsNorm n s f := by
  rw [hsNorm_eq_eLpNorm n s f hf] at hfin ⊢
  have hle : eLpNorm (FT n (hf.toLp f)) 1 volume ≤ eLpNorm (wneg n s) 2 volume *
      eLpNorm (wF n s (hf.toLp f)) 2 volume := by
    rw [FT_eq_wneg_mul_wF s]
    exact eLpNorm_smul_le_mul_eLpNorm (aestronglyMeasurable_wF n s _)
      (continuous_wneg s).aestronglyMeasurable
  refine ⟨?_, hle⟩
  rw [← memLp_one_iff_integrable]
  refine ⟨Lp.aestronglyMeasurable _, hle.trans_lt (ENNReal.mul_lt_top (memLp_wneg hs).2 hfin)⟩

/-- Fourier inversion for `Hˢ` functions, `s > n/2`. -/
lemma ae_eq_fourierInv_of_hsNorm {s : ℝ} (hs : (n : ℝ) / 2 < s)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (hf : MemLp f 2 volume) (hfin : hsNorm n s f < ⊤) :
    f =ᵐ[volume] 𝓕⁻ (FT n (hf.toLp f) : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have h1 := (integrable_FT_of_hsNorm hs f hf hfin).1
  have h2 : MemLp (FT n (hf.toLp f) : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume := Lp.memLp _
  have := FT_symm_toLp_ae _ h1 h2
  rw [Lp.toLp_coeFn, LinearIsometryEquiv.symm_apply_apply] at this
  exact hf.coeFn_toLp.symm.trans this

/-- Sobolev embedding `Hˢ ⊂ L^∞` for `s > n/2`. -/
theorem eLpNorm_top_le_hsNorm {s : ℝ} (hs : (n : ℝ) / 2 < s) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    eLpNorm f ⊤ volume ≤ eLpNorm (wneg n s) 2 volume * hsNorm n s f := by
  by_cases hfin : hsNorm n s f < ⊤
  swap
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin, ENNReal.mul_top]
    · exact le_top
    · intro h0
      rw [eLpNorm_eq_zero_iff (continuous_wneg s).aestronglyMeasurable (by norm_num)] at h0
      have := h0.exists
      obtain ⟨ξ, hξ⟩ := (h0.and_frequently (Eventually.frequently (Eventually.of_forall
        (p := fun _ => True) (fun _ => trivial)))).exists
      simp only [wneg, Pi.zero_apply, Complex.ofReal_eq_zero] at hξ
      exact (Real.rpow_pos_of_pos (wt_pos n ξ) _).ne' hξ.1
  have hf : MemLp f 2 volume := by
    by_contra h
    rw [hsNorm_of_not_memLp n s f h] at hfin
    exact lt_irrefl _ hfin
  obtain ⟨hint, hle⟩ := integrable_FT_of_hsNorm hs f hf hfin
  rw [eLpNorm_congr_ae (ae_eq_fourierInv_of_hsNorm hs f hf hfin)]
  refine le_trans ?_ hle
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  refine Eventually.of_forall fun x => ?_
  rw [eLpNorm_one_eq_lintegral_enorm, Real.fourierInv_eq]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  congr 1; ext ξ
  rw [← ofReal_norm, ← ofReal_norm, Circle.norm_smul]

end HunterPDE.Semilinear

end

/-! ## Part: Heat -/
section

open MeasureTheory SchwartzMap Filter Complex
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

/-! ### Multiplication operators on L² -/

lemma memLp_mul_of_bdd (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ ξ, ‖φ ξ‖ ≤ C) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun ξ => φ ξ * F ξ) 2 volume :=
  (Lp.memLp F).of_le_mul (c := C)
    (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
    (Eventually.of_forall fun ξ => by rw [norm_mul]; gcongr; exact hC ξ)

/-- multiplication by a bounded continuous function, as a continuous linear operator on L² -/
noncomputable def mulL2 (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ ξ, ‖φ ξ‖ ≤ C) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun F => (memLp_mul_of_bdd φ hφ C hC F).toLp _
      map_add' := fun F G => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add F G] with ξ h
        rw [h, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c F => by
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c F] with ξ h
        simp only [h, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    (max C 0) (fun F => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp]
      have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) (μ := volume)
        (f := fun ξ => φ ξ * F ξ) (g := F) (c := max C 0)
        (Eventually.of_forall fun ξ => by
          rw [norm_mul]; gcongr; exact (hC ξ).trans (le_max_left _ _))
      rw [Lp.norm_def, ← ENNReal.toReal_ofReal (le_max_right C 0), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.eLpNorm_ne_top F)) this)

lemma coeFn_mulL2 (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ ξ, ‖φ ξ‖ ≤ C) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (mulL2 φ hφ C hC F : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ => φ ξ * F ξ :=
  (memLp_mul_of_bdd φ hφ C hC F).coeFn_toLp

lemma norm_mulL2_le (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ ξ, ‖φ ξ‖ ≤ C) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖mulL2 φ hφ C hC F‖ ≤ C * ‖F‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ((mulL2 φ hφ C hC).le_opNorm F).trans ?_
  gcongr
  refine (LinearMap.mkContinuous_norm_le' _ _).trans ?_
  exact max_le (max_le le_rfl hC0) hC0

/-! ### The heat kernel -/

lemma heatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ heatKernel n t x := by
  unfold heatKernel; positivity

lemma heatKernel_sub_comm (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t (x - y) = heatKernel n t (y - x) := by
  unfold heatKernel; rw [norm_sub_rev]

lemma continuous_heatKernel (t : ℝ) : Continuous (heatKernel n t) := by
  unfold heatKernel; fun_prop

/-- the Gaussian Fourier multiplier `exp(-4π²t|ξ|²)` -/
noncomputable def gaussM (n : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((Real.exp (-(4 * Real.pi ^ 2 * t) * ‖ξ‖ ^ 2) : ℝ) : ℂ)

lemma continuous_gaussM (t : ℝ) : Continuous (gaussM n t) := by
  unfold gaussM; fun_prop

lemma norm_gaussM_le {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) : ‖gaussM n t ξ‖ ≤ 1 := by
  unfold gaussM
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have : 0 ≤ 4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 := by positivity
  nlinarith

/-- the Gaussian integral giving the heat kernel -/
lemma integral_gaussM_exp {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), cexp (-((4 * Real.pi ^ 2 * t : ℝ) : ℂ) * ‖ξ‖ ^ 2 +
      (2 * Real.pi * I) * (inner ℝ z ξ : ℂ)) = (heatKernel n t z : ℂ) := by
  have hb : 0 < (((4 * Real.pi ^ 2 * t : ℝ) : ℂ)).re := by
    simp only [ofReal_re]; positivity
  have := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb (2 * Real.pi * I) z
  rw [this]
  simp only [finrank_euclideanSpace, Fintype.card_fin, heatKernel]
  have hpos : 0 < 4 * Real.pi * t := by positivity
  have e1 : ((Real.pi : ℂ) / ((4 * Real.pi ^ 2 * t : ℝ) : ℂ)) ^ ((n : ℂ) / 2) =
      (((4 * Real.pi * t) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
    have : (Real.pi : ℂ) / ((4 * Real.pi ^ 2 * t : ℝ) : ℂ) = (((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [this, ← ofReal_natCast, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cpow (by positivity),
      Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, neg_div]
  have e2 : cexp ((2 * Real.pi * I) ^ 2 * ((‖z‖ : ℝ) : ℂ) ^ 2 /
      (4 * ((4 * Real.pi ^ 2 * t : ℝ) : ℂ))) = ((Real.exp (-‖z‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [e1, e2, ofReal_mul]

lemma integrable_gauss_real {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-b * ‖x‖ ^ 2)) := by
  have hb' : 0 < ((b : ℂ)).re := by simpa using hb
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb' 0
    (0 : EuclideanSpace ℝ (Fin n))).norm
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  rw [show (-(b : ℂ) * ((‖x‖ : ℝ) : ℂ) ^ 2) = ((-b * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

lemma heatKernel_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t x = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by
  unfold heatKernel; congr 2; ring

lemma integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel n t) := by
  rw [show heatKernel n t = _ from funext (heatKernel_eq t)]
  exact (integrable_gauss_real (by positivity)).const_mul _

lemma integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x, heatKernel n t x = 1 := by
  simp_rw [heatKernel_eq]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  rw [finrank_euclideanSpace, Fintype.card_fin]
  have hpos : 0 < 4 * Real.pi * t := by positivity
  have : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
  rw [this, neg_div, Real.rpow_neg hpos.le, inv_mul_cancel₀ (by positivity)]

lemma heatKernel_le {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t x ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by
  rw [heatKernel_eq]
  have h1 : Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : 0 ≤ 1 / (4 * t) * ‖x‖ ^ 2 := by positivity
    linarith
  calc _ ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * 1 := by gcongr
    _ = _ := mul_one _

lemma memLp_heatKernel {t : ℝ} (ht : 0 < t) : MemLp (heatKernel n t) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_heatKernel t).aestronglyMeasurable]
  refine ((integrable_heatKernel ht).const_mul ((4 * Real.pi * t) ^ (-(n : ℝ) / 2))).mono'
    ((continuous_heatKernel t).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h0 := heatKernel_nonneg ht x
  rw [norm_pow, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h0, sq]
  exact mul_le_mul_of_nonneg_right (heatKernel_le ht x) h0

/-- translates of the heat kernel are in L² -/
lemma memLp_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun y => (heatKernel n t (x - y) : ℂ)) 2 volume := by
  have h : MemLp (fun y => (heatKernel n t y : ℂ)) 2 volume := (memLp_heatKernel ht).ofReal
  exact h.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

lemma integrable_heatKernel_mul {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n))
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun y => (heatKernel n t (x - y) : ℂ) * F y) volume :=
  (memLp_heatKernel_sub ht x).integrable_mul (Lp.memLp F)

lemma heatSemigroup_of_pos {t : ℝ} (ht : 0 < t) (h : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatSemigroup n t h x = ∫ y, (heatKernel n t (x - y) : ℂ) * h y := by
  simp [heatSemigroup, not_le.2 ht]

lemma heatSemigroup_real_of_pos {t : ℝ} (ht : 0 < t) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatSemigroup (𝕜 := ℝ) n t h x = ∫ y, heatKernel n t (x - y) * h y := by
  simp [heatSemigroup, not_le.2 ht]

lemma heatSemigroup_congr_ae {t : ℝ} (ht : 0 < t) {𝕜 : Type*} [RCLike 𝕜]
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → 𝕜} (h : h₁ =ᵐ[volume] h₂) :
    heatSemigroup n t h₁ = heatSemigroup n t h₂ := by
  ext x
  simp only [heatSemigroup, not_le.2 ht, if_false]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

/-- the heat semigroup commutes with the inclusion `ℝ → ℂ` -/
lemma heatSemigroup_ofReal (t : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatSemigroup n t (fun y => (h y : ℂ)) x = (heatSemigroup (𝕜 := ℝ) n t h x : ℂ) := by
  by_cases ht : t ≤ 0
  · simp [heatSemigroup, ht]
  · simp only [heatSemigroup, ht, if_false]
    rw [← integral_complex_ofReal]
    congr 1; ext y; push_cast; rfl

end HunterPDE.Semilinear

end

/-! ## Part: HeatFT -/
section

open MeasureTheory SchwartzMap Filter Complex
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

lemma integrable_gaussM {t : ℝ} (ht : 0 < t) : Integrable (gaussM n t) := by
  unfold gaussM
  exact (integrable_gauss_real (n := n) (by positivity)).ofReal

/-- the inverse Fourier transform of `m_t 𝓕ψ` is the heat semigroup applied to `ψ` -/
lemma fourierInv_gaussM_mul_fourier {t : ℝ} (ht : 0 < t) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (hψ : Integrable ψ) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (fun ξ => gaussM n t ξ * 𝓕 ψ ξ) y = ∫ x, (heatKernel n t (y - x) : ℂ) * ψ x := by
  set φ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ => gaussM n t ξ * (𝐞 (inner ℝ ξ y) : ℂ)
  have hφ : Integrable φ := by
    refine (integrable_gaussM ht).mul_bdd (c := 1) ?_ (Eventually.of_forall fun ξ => le_of_eq (Circle.norm_coe _))
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have h1 : 𝓕⁻ (fun ξ => gaussM n t ξ * 𝓕 ψ ξ) y = ∫ ξ, 𝓕 ψ ξ • φ ξ := by
    rw [Real.fourierInv_eq]
    congr 1; ext ξ
    simp only [φ, Circle.smul_def, smul_eq_mul]
    ring
  rw [h1, integral_fourier_smul_eq_of_integrable ψ φ hψ hφ]
  congr 1; ext x
  rw [smul_eq_mul, mul_comm]
  congr 1
  rw [Real.fourier_eq, ← integral_gaussM_exp ht (y - x)]
  congr 1; ext ξ
  simp only [φ, gaussM, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ofReal_exp]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [inner_sub_left, real_inner_comm ξ y, real_inner_comm ξ x]
  push_cast
  ring

lemma integral_norm_heat_mul_le {t : ℝ} (ht : 0 < t)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, ‖(heatKernel n t (x - y) : ℂ)‖ * ‖F y‖ ≤
      ((∫ y, heatKernel n t y ^ 2) + ∫ y, ‖F y‖ ^ 2) / 2 := by
  have hK2 : Integrable (fun y => heatKernel n t (x - y) ^ 2) := by
    have := (memLp_two_iff_integrable_sq_norm (continuous_heatKernel (n := n) t).aestronglyMeasurable).1
      (memLp_heatKernel ht)
    simp only [Real.norm_eq_abs, sq_abs] at this
    exact this.comp_sub_left x
  have hF2 : Integrable (fun y => ‖F y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
  calc ∫ y, ‖(heatKernel n t (x - y) : ℂ)‖ * ‖F y‖
      ≤ ∫ y, (heatKernel n t (x - y) ^ 2 + ‖F y‖ ^ 2) / 2 := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity)
        · exact (hK2.add hF2).div_const 2
        · refine Eventually.of_forall fun y => ?_
          simp only [Complex.norm_real, Real.norm_eq_abs]
          nlinarith [sq_nonneg (|heatKernel n t (x - y)| - ‖F y‖), sq_abs (heatKernel n t (x - y))]
    _ = ((∫ y, heatKernel n t y ^ 2) + ∫ y, ‖F y‖ ^ 2) / 2 := by
        rw [integral_div, integral_add hK2 hF2,
          integral_sub_left_eq_self (fun y => heatKernel n t y ^ 2) volume x]

/-- L² estimate of the heat convolution, pointwise -/
lemma norm_heat_L2_le {t : ℝ} (ht : 0 < t)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (x : EuclideanSpace ℝ (Fin n)) :
    ‖heatSemigroup n t (F : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ≤
      ((∫ y, heatKernel n t y ^ 2) + ∫ y, ‖F y‖ ^ 2) / 2 := by
  rw [heatSemigroup_of_pos ht]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_mul]
  exact integral_norm_heat_mul_le ht F x

lemma aestronglyMeasurable_heat {t : ℝ} (ht : 0 < t)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable (heatSemigroup n t (F : EuclideanSpace ℝ (Fin n) → ℂ)) volume := by
  rw [show heatSemigroup n t (F : EuclideanSpace ℝ (Fin n) → ℂ) =
    fun x => ∫ y, (heatKernel n t (x - y) : ℂ) * F y from funext (heatSemigroup_of_pos ht _)]
  apply AEStronglyMeasurable.integral_prod_right' (f := fun p :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (heatKernel n t (p.1 - p.2) : ℂ) * F p.2)
  apply AEStronglyMeasurable.mul
  · exact (Continuous.aestronglyMeasurable (by
      have := continuous_heatKernel (n := n) t; fun_prop))
  · exact (Lp.aestronglyMeasurable F).comp_snd

lemma memLp_top_heat {t : ℝ} (ht : 0 < t)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (heatSemigroup n t (F : EuclideanSpace ℝ (Fin n) → ℂ)) ⊤ volume :=
  memLp_top_of_bound (aestronglyMeasurable_heat ht F) _
    (Eventually.of_forall fun x => norm_heat_L2_le ht F x)

lemma inner_FT_symm (a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    inner ℂ a ((FT n).symm b) = inner ℂ (FT n a) b := by
  conv_lhs => rw [← (FT n).inner_map_map a ((FT n).symm b)]
  simp

lemma inner_FT_symm' (a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    inner ℂ ((FT n).symm a) b = inner ℂ a (FT n b) := by
  conv_lhs => rw [← (FT n).inner_map_map ((FT n).symm a) b]
  simp

lemma inner_mulL2_gaussM {t : ℝ} (ht : 0 ≤ t)
    (a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    inner ℂ a (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht) b) =
      inner ℂ (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht) a) b := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht) a,
    coeFn_mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht) b] with x ha hb
  rw [ha, hb]
  simp only [RCLike.inner_apply, map_mul, gaussM, Complex.conj_ofReal]
  ring

/-- the test-function side computation for the heat multiplier identity -/
lemma heat_FT_testfn {t : ℝ} (ht : 0 < t) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (hψ1 : Integrable ψ) (hψ2 : MemLp ψ 2 volume) :
    ((FT n).symm (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le)
      (FT n (hψ2.toLp ψ))) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun y => ∫ x, (heatKernel n t (y - x) : ℂ) * ψ x := by
  set φ₀ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ => gaussM n t ξ * 𝓕 ψ ξ
  have hae : (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le)
      (FT n (hψ2.toLp ψ)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] φ₀ := by
    filter_upwards [coeFn_mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le)
      (FT n (hψ2.toLp ψ)), FT_toLp_ae ψ hψ1 hψ2] with ξ h1 h2
    rw [h1, h2]
  have h02 : MemLp φ₀ 2 volume := (Lp.memLp _).ae_eq hae
  have h01 : Integrable φ₀ := by
    refine (integrable_gaussM ht).mul_bdd (c := ∫ v, ‖ψ v‖)
      (continuous_fourier_of_integrable hψ1).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have heq : mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le)
      (FT n (hψ2.toLp ψ)) = h02.toLp φ₀ := by
    rw [← Lp.toLp_coeFn (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le)
      (FT n (hψ2.toLp ψ))) (Lp.memLp _)]
    exact MemLp.toLp_congr _ _ hae
  rw [heq]
  refine (FT_symm_toLp_ae φ₀ h01 h02).trans (Eventually.of_forall fun y => ?_)
  exact fourierInv_gaussM_mul_fourier ht ψ hψ1 y

/-- Fubini for the heat convolution tested against an integrable function -/
lemma integral_mul_heat_swap {t : ℝ} (ht : 0 < t) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (hψc : Continuous ψ) (hψ1 : Integrable ψ)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∫ x, ψ x * ∫ y, (heatKernel n t (x - y) : ℂ) * F y =
      ∫ y, (∫ x, (heatKernel n t (y - x) : ℂ) * ψ x) * F y := by
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x y => ψ x * ((heatKernel n t (x - y) : ℂ) * F y)
  have hfm : AEStronglyMeasurable (Function.uncurry f) (volume.prod volume) := by
    apply AEStronglyMeasurable.mul
    · exact (hψc.comp continuous_fst).aestronglyMeasurable
    apply AEStronglyMeasurable.mul
    · exact (Continuous.aestronglyMeasurable (by
        have := continuous_heatKernel (n := n) t; fun_prop))
    · exact (Lp.aestronglyMeasurable F).comp_snd
  have hfi : Integrable (Function.uncurry f) (volume.prod volume) := by
    rw [integrable_prod_iff hfm]
    constructor
    · exact Eventually.of_forall fun x => by
        simpa [f] using (integrable_heatKernel_mul ht x F).const_mul (ψ x)
    · refine (hψ1.norm.mul_const (((∫ y, heatKernel n t y ^ 2) + ∫ y, ‖F y‖ ^ 2) / 2)).mono'
        hfm.norm.integral_prod_right' (Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry_apply_pair, f, norm_mul]
      rw [integral_const_mul, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact integral_norm_heat_mul_le ht F x
  calc ∫ x, ψ x * ∫ y, (heatKernel n t (x - y) : ℂ) * F y
      = ∫ x, ∫ y, f x y := by
        congr 1; ext x; rw [← integral_const_mul]
    _ = ∫ y, ∫ x, f x y := integral_integral_swap hfi
    _ = ∫ y, (∫ x, (heatKernel n t (y - x) : ℂ) * ψ x) * F y := by
        congr 1; ext y
        simp only [f]
        rw [← integral_mul_const]
        congr 1; ext x
        rw [heatKernel_sub_comm]; ring

/-- **Heat multiplier identity**: for `t > 0` and `F ∈ L²`,
`𝓕⁻¹(e^{-4π²t|ξ|²} 𝓕F) = e^{tΔ}F` almost everywhere. -/
theorem heat_FT {t : ℝ} (ht : 0 < t) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ((FT n).symm (mulL2 (gaussM n t) (continuous_gaussM t) 1 (norm_gaussM_le ht.le) (FT n F)) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] heatSemigroup n t (F : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have h1 := (memLp_top_heat ht F).locallyIntegrable le_top
  have h2 := (Lp.memLp ((FT n).symm (mulL2 (gaussM n t) (continuous_gaussM t) 1
    (norm_gaussM_le ht.le) (FT n F)))).locallyIntegrable (by norm_num)
  refine ae_eq_of_integral_contDiff_smul_eq h2 h1 ?_
  intro g hg hgc
  have hψc : Continuous (fun x => (g x : ℂ)) := Complex.continuous_ofReal.comp hg.continuous
  have hψs : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hψ2 : MemLp (fun x => (g x : ℂ)) 2 volume := hψc.memLp_of_hasCompactSupport hψs
  have hψ1 : Integrable (fun x => (g x : ℂ)) := hψc.integrable_of_hasCompactSupport hψs
  have hQ := heat_FT_testfn ht _ hψ1 hψ2
  have hQr : ∀ y, (starRingEnd ℂ) (∫ x, (heatKernel n t (y - x) : ℂ) * (g x : ℂ)) =
      ∫ x, (heatKernel n t (y - x) : ℂ) * (g x : ℂ) := by
    intro y
    rw [← integral_conj]
    congr 1; ext x
    simp [map_mul, Complex.conj_ofReal]
  have e1 : ∫ x, g x • ((FT n).symm (mulL2 (gaussM n t) (continuous_gaussM t) 1
      (norm_gaussM_le ht.le) (FT n F)) : EuclideanSpace ℝ (Fin n) → ℂ) x =
      inner ℂ (hψ2.toLp _) ((FT n).symm (mulL2 (gaussM n t) (continuous_gaussM t) 1
        (norm_gaussM_le ht.le) (FT n F))) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ2.coeFn_toLp] with x hx
    rw [hx]
    simp [RCLike.inner_apply, Complex.real_smul, mul_comm]
  rw [e1, inner_FT_symm, inner_mulL2_gaussM ht.le, ← inner_FT_symm', L2.inner_def]
  simp_rw [heatSemigroup_of_pos ht, Complex.real_smul]
  rw [integral_mul_heat_swap ht _ hψc hψ1 F]
  apply integral_congr_ae
  filter_upwards [hQ] with y hy
  rw [RCLike.inner_apply, hy, hQr, mul_comm]

end HunterPDE.Semilinear

end

/-! ## Part: Ops -/
section

open MeasureTheory Filter Complex
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

/-- lintegral form of finiteness of the L² norm -/
lemma lintegral_enorm_sq_lt_top (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∫⁻ ξ, ‖v ξ‖ₑ ^ 2 < ⊤ := by
  have h := Lp.eLpNorm_lt_top v
  rw [eLpNorm_two_eq] at h
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact lt_irrefl _ h

/-- dominated convergence for multiplication operators on L² -/
lemma tendsto_mulL2 {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ) (φ0 : EuclideanSpace ℝ (Fin n) → ℂ)
    (hφ : ∀ i, Continuous (φ i)) (hφ0 : Continuous φ0) (Ci : ι → ℝ) (hCi : ∀ i ξ, ‖φ i ξ‖ ≤ Ci i)
    (C0 : ℝ) (hC0 : ∀ ξ, ‖φ0 ξ‖ ≤ C0) (C : ℝ) (hC : ∀ᶠ i in l, ∀ ξ, ‖φ i ξ‖ ≤ C)
    (hlim : ∀ ξ, Tendsto (fun i => φ i ξ) l (𝓝 (φ0 ξ)))
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Tendsto (fun i => mulL2 (φ i) (hφ i) (Ci i) (hCi i) v) l (𝓝 (mulL2 φ0 hφ0 C0 hC0 v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have key : ∀ i, ‖mulL2 (φ i) (hφ i) (Ci i) (hCi i) v - mulL2 φ0 hφ0 C0 hC0 v‖ =
      (eLpNorm (fun ξ => (φ i ξ - φ0 ξ) * v ξ) 2 volume).toReal := by
    intro i
    rw [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (mulL2 (φ i) (hφ i) (Ci i) (hCi i) v) (mulL2 φ0 hφ0 C0 hC0 v),
      coeFn_mulL2 (φ i) (hφ i) (Ci i) (hCi i) v, coeFn_mulL2 φ0 hφ0 C0 hC0 v] with ξ h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]; ring
  simp_rw [key]
  have hvm : Measurable (v : EuclideanSpace ℝ (Fin n) → ℂ) := (Lp.stronglyMeasurable v).measurable
  have hint : Tendsto (fun i => ∫⁻ ξ, ‖(φ i ξ - φ0 ξ) * v ξ‖ₑ ^ 2) l (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := volume) (l := l)
      (F := fun i ξ => ‖(φ i ξ - φ0 ξ) * v ξ‖ₑ ^ 2) (f := fun _ => 0)
      (fun ξ => ENNReal.ofReal ((C + C0) ^ 2) * ‖v ξ‖ₑ ^ 2)
      (Eventually.of_forall fun i => (((hφ i).measurable.sub hφ0.measurable).mul hvm).enorm.pow_const 2)
      (hC.mono fun i hi => Eventually.of_forall fun ξ => by
        rw [enorm_mul, mul_pow]
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : ‖φ i ξ - φ0 ξ‖ ≤ C + C0 := by
          calc _ ≤ ‖φ i ξ‖ + ‖φ0 ξ‖ := norm_sub_le _ _
            _ ≤ C + C0 := by linarith [hi ξ, hC0 ξ]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (by rw [lintegral_const_mul _ (hvm.enorm.pow_const 2)]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_sq_lt_top v).ne)
      (Eventually.of_forall fun ξ => by
        have h1 : Tendsto (fun i => (φ i ξ - φ0 ξ) * v ξ) l (𝓝 ((φ0 ξ - φ0 ξ) * v ξ)) :=
          ((hlim ξ).sub tendsto_const_nhds).mul tendsto_const_nhds
        rw [sub_self, zero_mul] at h1
        have h2 := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
          (continuous_enorm.continuousAt.tendsto.comp h1)
        rw [enorm_zero, zero_pow two_ne_zero] at h2
        exact h2)
    simpa using this
  have h2 : Tendsto (fun i => eLpNorm (fun ξ => (φ i ξ - φ0 ξ) * v ξ) 2 volume) l (𝓝 0) := by
    simp_rw [eLpNorm_two_eq]
    have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hint
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    exact this
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  rw [ENNReal.toReal_zero] at this
  exact this

/-! ### Weights and the operators of the fixed-point argument -/

/-- `w^β` as a complex function -/
noncomputable def wpow (n : ℕ) (β : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((wt n ξ ^ β : ℝ) : ℂ)

lemma continuous_wpow (β : ℝ) : Continuous (wpow n β) := by
  unfold wpow
  exact Complex.continuous_ofReal.comp ((continuous_wt n).rpow_const
      (fun ξ => Or.inl (wt_pos n ξ).ne'))

lemma norm_wpow_le_one {β : ℝ} (hβ : β ≤ 0) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖wpow n β ξ‖ ≤ 1 := by
  unfold wpow
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (wt_pos n ξ).le _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_wt n ξ) hβ

lemma wpow_mul_wpow (β γ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    wpow n β ξ * wpow n γ ξ = wpow n (β + γ) ξ := by
  unfold wpow
  rw [← Complex.ofReal_mul, ← Real.rpow_add (wt_pos n ξ)]

lemma wpow_zero (ξ : EuclideanSpace ℝ (Fin n)) : wpow n 0 ξ = 1 := by
  simp [wpow]

/-- the smoothing multiplier `w^α e^{-4π²τ|ξ|²}` -/
noncomputable def sigma (n : ℕ) (α τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  wpow n α ξ * gaussM n τ ξ

lemma continuous_sigma (α τ : ℝ) : Continuous (sigma n α τ) :=
  (continuous_wpow α).mul (continuous_gaussM τ)

lemma rpow_le_exp_self {α y : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hy : 0 ≤ y) :
    y ^ α ≤ Real.exp y := by
  rcases le_or_gt y 1 with h | h
  · exact (Real.rpow_le_one hy h hα0).trans (Real.one_le_exp hy)
  · calc y ^ α ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le hα1
      _ = y := Real.rpow_one y
      _ ≤ y + 1 := by linarith
      _ ≤ Real.exp y := Real.add_one_le_exp y

/-- **smoothing bound** for the heat multiplier (Lemma 5.50, constant `1` for `α ≤ 1`) -/
lemma norm_sigma_le {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ‖sigma n α τ ξ‖ ≤ Real.exp τ * τ ^ (-α) := by
  unfold sigma wpow gaussM
  have hw := wt_pos n ξ
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have e1 : -(4 * Real.pi ^ 2 * τ) * ‖ξ‖ ^ 2 = τ - τ * wt n ξ := by unfold wt; ring
  rw [e1, Real.exp_sub]
  have hy := rpow_le_exp_self hα0 hα1 (by positivity : 0 ≤ τ * wt n ξ)
  rw [Real.mul_rpow hτ.le hw.le] at hy
  have hτa : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
  have hE : 0 < Real.exp (τ * wt n ξ) := Real.exp_pos _
  rw [Real.rpow_neg hτ.le]
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm (wt n ξ ^ α), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos τ).le
  rw [← div_eq_mul_inv, div_le_iff₀ hE, inv_mul_eq_div, le_div_iff₀ hτa]
  linarith

/-- the smoothing operator `S_τ = w^α e^{-τA}` on the Fourier side (`0 < τ`, `0 ≤ α ≤ 1`) -/
noncomputable def Sop (n : ℕ) (α τ : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if h : 0 < τ ∧ 0 ≤ α ∧ α ≤ 1 then
    mulL2 (sigma n α τ) (continuous_sigma α τ) (Real.exp τ * τ ^ (-α))
      (norm_sigma_le h.2.1 h.2.2 h.1)
  else 0

/-- the heat semigroup on the Fourier side (`τ ≥ 0`) -/
noncomputable def Eop (n : ℕ) (τ : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if h : 0 ≤ τ then mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le h) else 0

/-- recovery of the physical function from the weighted Fourier transform:
`P W = 𝓕⁻¹(w^{-α} W)` -/
noncomputable def Pop (n : ℕ) (α : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if h : 0 ≤ α then
    (FT n).symm.toLinearIsometry.toContinuousLinearMap ∘L
      mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith))
  else 0

lemma Sop_of_pos {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ : 0 < τ) :
    Sop n α τ = mulL2 (sigma n α τ) (continuous_sigma α τ) (Real.exp τ * τ ^ (-α))
      (norm_sigma_le hα0 hα1 hτ) := by
  simp [Sop, hτ, hα0, hα1]

lemma Sop_of_nonpos {α τ : ℝ} (hτ : τ ≤ 0) : Sop n α τ = 0 := by
  simp [Sop, not_lt.2 hτ]

lemma Eop_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) :
    Eop n τ = mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ) := by
  simp [Eop, hτ]

lemma Pop_apply {α : ℝ} (hα : 0 ≤ α) (W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Pop n α W = (FT n).symm
      (mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith)) W) := by
  simp [Pop, hα]

lemma norm_Sop_le {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖Sop n α τ v‖ ≤ Real.exp τ * τ ^ (-α) * ‖v‖ := by
  rw [Sop_of_pos hα0 hα1 hτ]; exact norm_mulL2_le _ _ _ _ v

lemma norm_Eop_le {τ : ℝ} (hτ : 0 ≤ τ)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ‖Eop n τ v‖ ≤ ‖v‖ := by
  rw [Eop_of_nonneg hτ]
  have := norm_mulL2_le _ (continuous_gaussM τ) 1 (norm_gaussM_le (n := n) hτ) v
  linarith

lemma norm_Pop_le {α : ℝ} (hα : 0 ≤ α)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ‖Pop n α v‖ ≤ ‖v‖ := by
  rw [Pop_apply hα, LinearIsometryEquiv.norm_map]
  have := norm_mulL2_le _ (continuous_wpow (n := n) (-α)) 1 (norm_wpow_le_one (by linarith)) v
  linarith

lemma FT_Pop {α : ℝ} (hα : 0 ≤ α) (W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (FT n (Pop n α W) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ => wpow n (-α) ξ * W ξ := by
  rw [Pop_apply hα, LinearIsometryEquiv.apply_symm_apply]
  exact coeFn_mulL2 _ _ _ _ W

/-- `P ∘ S_τ = 𝓕⁻¹ ∘ e^{-τA}` -/
lemma Pop_Sop {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Pop n α (Sop n α τ v) =
      (FT n).symm (mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ.le) v) := by
  rw [Pop_apply hα0, Sop_of_pos hα0 hα1 hτ]
  congr 1
  apply Lp.ext
  filter_upwards [coeFn_mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ.le) v,
    coeFn_mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith))
      (mulL2 (sigma n α τ) (continuous_sigma α τ) (Real.exp τ * τ ^ (-α))
        (norm_sigma_le hα0 hα1 hτ) v),
    coeFn_mulL2 (sigma n α τ) (continuous_sigma α τ) (Real.exp τ * τ ^ (-α))
        (norm_sigma_le hα0 hα1 hτ) v] with ξ h1 h2 h3
  rw [h1, h2, h3]
  simp only [sigma]
  rw [← mul_assoc, ← mul_assoc, wpow_mul_wpow, neg_add_cancel, wpow_zero, one_mul]

/-- `P ∘ E_τ = 𝓕⁻¹ ∘ e^{-τA} ∘ w^{-α}` -/
lemma Pop_Eop {α τ : ℝ} (hα0 : 0 ≤ α) (hτ : 0 ≤ τ)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Pop n α (Eop n τ v) = (FT n).symm (mulL2 (gaussM n τ) (continuous_gaussM τ) 1
      (norm_gaussM_le hτ) (mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1
        (norm_wpow_le_one (by linarith)) v)) := by
  rw [Pop_apply hα0, Eop_of_nonneg hτ]
  congr 1
  apply Lp.ext
  filter_upwards [coeFn_mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ)
      (mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith)) v),
    coeFn_mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith))
      (mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ) v),
    coeFn_mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith)) v,
    coeFn_mulL2 (gaussM n τ) (continuous_gaussM τ) 1 (norm_gaussM_le hτ) v] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- the `H^{2α}` norm of `P W` is the `L²` norm of `W` -/
lemma hsNorm_Pop {α : ℝ} (hα : 0 ≤ α) (W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    hsNorm n (2 * α) (Pop n α W : EuclideanSpace ℝ (Fin n) → ℂ) = eLpNorm W 2 volume := by
  rw [hsNorm_eq_eLpNorm n (2 * α) _ (Lp.memLp _), Lp.toLp_coeFn]
  apply eLpNorm_congr_ae
  filter_upwards [FT_Pop hα W] with ξ h
  simp only [wF, h]
  rw [← mul_assoc]
  have : ((wt n ξ ^ (2 * α / 2) : ℝ) : ℂ) = wpow n α ξ := by
    unfold wpow; congr 2; ring
  rw [this, wpow_mul_wpow, add_neg_cancel, wpow_zero, one_mul]

/-- the Sobolev embedding on the Fourier side -/
lemma eLpNorm_top_Pop_le {α : ℝ} (hα : (n : ℝ) / 4 < α)
    (W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    eLpNorm (Pop n α W : EuclideanSpace ℝ (Fin n) → ℂ) ⊤ volume ≤
      eLpNorm (wneg n (2 * α)) 2 volume * eLpNorm W 2 volume := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
  rw [← hsNorm_Pop hα0 W]
  exact eLpNorm_top_le_hsNorm (by linarith) _

end HunterPDE.Semilinear

end

/-! ## Part: Nonlin -/
section

open MeasureTheory Filter Complex
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

/-- local Lipschitz constant of `a ↦ λa − γa^m` on `[-M, M]` -/
noncomputable def Lcst (lam gam : ℝ) (m : ℕ) (M : ℝ) : ℝ := |lam| + |gam| * m * M ^ (m - 1)

lemma Lcst_nonneg (lam gam : ℝ) (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ Lcst lam gam m M := by
  unfold Lcst; positivity

lemma Lcst_mono (lam gam : ℝ) (m : ℕ) {M M' : ℝ} (hM : 0 ≤ M) (h : M ≤ M') :
    Lcst lam gam m M ≤ Lcst lam gam m M' := by
  unfold Lcst
  gcongr

lemma nem_pt_lip (lam gam : ℝ) {m : ℕ} {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |(lam * a - gam * a ^ m) - (lam * b - gam * b ^ m)| ≤ Lcst lam gam m M * |a - b| := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have e : (lam * a - gam * a ^ m) - (lam * b - gam * b ^ m) =
      lam * (a - b) - gam * (a ^ m - b ^ m) := by ring
  rw [e]
  have h1 : |a ^ m - b ^ m| ≤ |a - b| * m * M ^ (m - 1) := by
    refine (abs_pow_sub_pow_le a b m).trans ?_
    gcongr
    exact max_le ha hb
  calc |lam * (a - b) - gam * (a ^ m - b ^ m)|
      ≤ |lam * (a - b)| + |gam * (a ^ m - b ^ m)| := abs_sub _ _
    _ = |lam| * |a - b| + |gam| * |a ^ m - b ^ m| := by rw [abs_mul, abs_mul]
    _ ≤ |lam| * |a - b| + |gam| * (|a - b| * m * M ^ (m - 1)) := by gcongr
    _ = Lcst lam gam m M * |a - b| := by unfold Lcst; ring

lemma nem_pt_bound (lam gam : ℝ) {m : ℕ} (hm : 1 ≤ m) {a M : ℝ} (ha : |a| ≤ M) :
    |lam * a - gam * a ^ m| ≤ Lcst lam gam m M * |a| := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have := nem_pt_lip lam gam (m := m) ha (b := 0) (by simpa using hM)
  simpa [zero_pow (by omega : m ≠ 0)] using this

/-- the nonlinearity applied to the real part of a complex function -/
noncomputable def nemC (lam gam : ℝ) (m : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((lam * (h x).re - gam * (h x).re ^ m : ℝ) : ℂ)

lemma aestronglyMeasurable_nemC (lam gam : ℝ) (m : ℕ) {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : AEStronglyMeasurable h volume) : AEStronglyMeasurable (nemC lam gam m h) volume := by
  unfold nemC
  have hre : AEStronglyMeasurable (fun x => (h x).re) volume :=
    (Complex.continuous_re.comp_aestronglyMeasurable hh)
  exact Complex.continuous_ofReal.comp_aestronglyMeasurable
    ((hre.const_mul lam).sub ((hre.pow m).const_mul gam))

lemma norm_nemC_le (lam gam : ℝ) {m : ℕ} (hm : 1 ≤ m) {M : ℝ} {z : ℂ} (hz : ‖z‖ ≤ M) :
    ‖((lam * z.re - gam * z.re ^ m : ℝ) : ℂ)‖ ≤ Lcst lam gam m M * ‖z‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hre : |z.re| ≤ M := (Complex.abs_re_le_norm z).trans hz
  refine (nem_pt_bound lam gam hm hre).trans ?_
  have hM : 0 ≤ M := (norm_nonneg z).trans hz
  gcongr
  · exact Lcst_nonneg lam gam m hM
  · exact Complex.abs_re_le_norm z

lemma norm_nemC_sub_le (lam gam : ℝ) (m : ℕ) {M : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖((lam * z.re - gam * z.re ^ m : ℝ) : ℂ) - ((lam * w.re - gam * w.re ^ m : ℝ) : ℂ)‖ ≤
      Lcst lam gam m M * ‖z - w‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |z.re| ≤ M := (Complex.abs_re_le_norm z).trans hz
  have h2 : |w.re| ≤ M := (Complex.abs_re_le_norm w).trans hw
  refine (nem_pt_lip lam gam h1 h2).trans ?_
  have hM : 0 ≤ M := (norm_nonneg z).trans hz
  gcongr
  · exact Lcst_nonneg lam gam m hM
  · rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _

lemma ae_norm_le_of_eLpNorm_top_le {f : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm f ⊤ volume ≤ ENNReal.ofReal M) : ∀ᵐ x ∂volume, ‖f x‖ ≤ M := by
  filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := f)] with x hx
  rw [eLpNorm_exponent_top] at h
  have := hx.trans h
  rw [← ofReal_norm] at this
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 this

open Classical in
/-- the Nemytskii operator on L² (zero outside its natural domain) -/
noncomputable def Nop (lam gam : ℝ) (m : ℕ)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if hh : MemLp (nemC lam gam m h) 2 volume then hh.toLp _ else 0

lemma memLp_nemC (lam gam : ℝ) {m : ℕ} (hm : 1 ≤ m) {M : ℝ}
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hb : ∀ᵐ x ∂volume, ‖h x‖ ≤ M) : MemLp (nemC lam gam m h) 2 volume :=
  (Lp.memLp h).of_le_mul (c := Lcst lam gam m M)
    (aestronglyMeasurable_nemC lam gam m (Lp.aestronglyMeasurable h))
    (hb.mono fun x hx => norm_nemC_le lam gam hm hx)

lemma coeFn_Nop (lam gam : ℝ) {m : ℕ} (hm : 1 ≤ m) {M : ℝ}
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hb : ∀ᵐ x ∂volume, ‖h x‖ ≤ M) :
    (Nop lam gam m h : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] nemC lam gam m h := by
  have hh := memLp_nemC lam gam hm h hb
  rw [Nop, dif_pos hh]
  exact hh.coeFn_toLp

lemma norm_Nop_sub_le (lam gam : ℝ) {m : ℕ} (hm : 1 ≤ m) {M : ℝ}
    (h₁ h₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hb₁ : ∀ᵐ x ∂volume, ‖h₁ x‖ ≤ M) (hb₂ : ∀ᵐ x ∂volume, ‖h₂ x‖ ≤ M) :
    ‖Nop lam gam m h₁ - Nop lam gam m h₂‖ ≤ Lcst lam gam m M * ‖h₁ - h₂‖ := by
  have hM : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hb₁.exists
    exact (norm_nonneg _).trans hx
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (Lcst_nonneg lam gam m hM),
    ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (Nop lam gam m h₁) (Nop lam gam m h₂), Lp.coeFn_sub h₁ h₂,
    coeFn_Nop lam gam hm h₁ hb₁, coeFn_Nop lam gam hm h₂ hb₂, hb₁, hb₂] with x e1 e2 e3 e4 b1 b2
  rw [e1, e2, Pi.sub_apply, Pi.sub_apply, e3, e4]
  exact norm_nemC_sub_le lam gam m b1 b2

lemma norm_Nop_le (lam gam : ℝ) {m : ℕ} (hm : 1 ≤ m) {M : ℝ}
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hb : ∀ᵐ x ∂volume, ‖h x‖ ≤ M) :
    ‖Nop lam gam m h‖ ≤ Lcst lam gam m M * ‖h‖ := by
  have hM : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hb.exists
    exact (norm_nonneg _).trans hx
  have h0 : Nop lam gam m (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_Nop lam gam hm (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (M := M) ((Lp.coeFn_zero ℂ 2 volume).mono fun x hx => by rw [hx]; simpa using hM),
      Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))] with x e1 e2 e3
    rw [e1, e3]
    simp [nemC, zero_pow (by omega : m ≠ 0)]
  have := norm_Nop_sub_le lam gam hm h 0 hb
    ((Lp.coeFn_zero ℂ 2 volume).mono fun x hx => by rw [hx]; simpa using hM)
  rwa [h0, sub_zero, sub_zero] at this

end HunterPDE.Semilinear

end

/-! ## Part: Duhamel -/
section

open MeasureTheory Filter Complex Set
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

local notation "L2" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

lemma continuous_sigma_param (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun τ => sigma n α τ ξ) := by
  unfold sigma gaussM; fun_prop

lemma tendsto_Sop_apply {α τ0 : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ0 : 0 < τ0) (v : L2) :
    Tendsto (fun τ => Sop n α τ v) (𝓝 τ0) (𝓝 (Sop n α τ0 v)) := by
  set τm : ℝ → ℝ := fun τ => max τ (τ0 / 2)
  have hτm : ∀ τ, 0 < τm τ := fun τ => lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hev : ∀ᶠ τ in 𝓝 τ0, τ0 / 2 < τ ∧ τ < 2 * τ0 :=
    (Ioo_mem_nhds (by linarith) (by linarith))
  have h1 : Tendsto (fun τ => mulL2 (sigma n α (τm τ)) (continuous_sigma α (τm τ))
      (Real.exp (τm τ) * (τm τ) ^ (-α)) (norm_sigma_le hα0 hα1 (hτm τ)) v) (𝓝 τ0)
      (𝓝 (mulL2 (sigma n α τ0) (continuous_sigma α τ0) (Real.exp τ0 * τ0 ^ (-α))
        (norm_sigma_le hα0 hα1 hτ0) v)) := by
    apply tendsto_mulL2 _ _ _ _ _ _ _ _ (Real.exp (2 * τ0) * (τ0 / 2) ^ (-α))
    · filter_upwards [hev] with τ hτ ξ
      refine (norm_sigma_le hα0 hα1 (hτm τ) ξ).trans ?_
      have e : τm τ = τ := max_eq_left hτ.1.le
      rw [e]
      exact mul_le_mul (Real.exp_le_exp.2 hτ.2.le)
        (Real.rpow_le_rpow_of_nonpos (by linarith) hτ.1.le (by linarith))
        (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
    · intro ξ
      have hc : Continuous τm := continuous_id.max continuous_const
      have := ((continuous_sigma_param (n := n) α ξ).comp hc).tendsto τ0
      simpa [τm, Function.comp_def, max_eq_left (by linarith : τ0 / 2 ≤ τ0)] using this
  rw [Sop_of_pos hα0 hα1 hτ0]
  refine h1.congr' ?_
  filter_upwards [hev] with τ hτ
  have e : τm τ = τ := max_eq_left hτ.1.le
  have hτ' : 0 < τ := by linarith [hτ.1]
  rw [Sop_of_pos hα0 hα1 hτ']
  simp only [e]

/-- joint continuity of `(τ, v) ↦ S_τ v` for `τ > 0` -/
lemma continuousAt_Sop {α τ0 : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ0 : 0 < τ0) (v0 : L2) :
    ContinuousAt (fun p : ℝ × L2 => Sop n α p.1 p.2) (τ0, v0) := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set C := Real.exp (2 * τ0) * (τ0 / 2) ^ (-α)
  have hev : ∀ᶠ p in 𝓝 (τ0, v0), τ0 / 2 < p.1 ∧ p.1 < 2 * τ0 :=
    (continuous_fst.tendsto (τ0, v0)).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hb : ∀ᶠ p in 𝓝 (τ0, v0), ‖Sop n α p.1 p.2 - Sop n α τ0 v0‖ ≤
      C * ‖p.2 - v0‖ + ‖Sop n α p.1 v0 - Sop n α τ0 v0‖ := by
    filter_upwards [hev] with p hp
    have hp0 : 0 < p.1 := by linarith [hp.1]
    calc ‖Sop n α p.1 p.2 - Sop n α τ0 v0‖
        = ‖Sop n α p.1 (p.2 - v0) + (Sop n α p.1 v0 - Sop n α τ0 v0)‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ ‖Sop n α p.1 (p.2 - v0)‖ + ‖Sop n α p.1 v0 - Sop n α τ0 v0‖ := norm_add_le _ _
      _ ≤ C * ‖p.2 - v0‖ + ‖Sop n α p.1 v0 - Sop n α τ0 v0‖ := by
          gcongr
          refine (norm_Sop_le hα0 hα1 hp0 _).trans ?_
          gcongr
          exact mul_le_mul (Real.exp_le_exp.2 hp.2.le)
            (Real.rpow_le_rpow_of_nonpos (by linarith) hp.1.le (by linarith))
            (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
  have t1 : Tendsto (fun p : ℝ × L2 => C * ‖p.2 - v0‖) (𝓝 (τ0, v0)) (𝓝 (C * 0)) := by
    apply Tendsto.const_mul
    have : Tendsto (fun p : ℝ × L2 => p.2 - v0) (𝓝 (τ0, v0)) (𝓝 (v0 - v0)) :=
      (continuous_snd.sub continuous_const).tendsto _
    rw [sub_self] at this
    simpa using this.norm
  have t2 : Tendsto (fun p : ℝ × L2 => ‖Sop n α p.1 v0 - Sop n α τ0 v0‖) (𝓝 (τ0, v0)) (𝓝 0) := by
    have := (tendsto_Sop_apply (n := n) hα0 hα1 hτ0 v0).comp (continuous_fst.tendsto (τ0, v0))
    rw [tendsto_iff_norm_sub_tendsto_zero] at this
    exact this
  simpa using t1.add t2

lemma continuousOn_Eop_apply (v : L2) : ContinuousOn (fun τ => Eop n τ v) (Ici 0) := by
  intro τ0 hτ0
  set τm : ℝ → ℝ := fun τ => max τ 0
  have hτm : ∀ τ, 0 ≤ τm τ := fun τ => le_max_right _ _
  have h1 : Tendsto (fun τ => mulL2 (gaussM n (τm τ)) (continuous_gaussM (τm τ)) 1
      (norm_gaussM_le (hτm τ)) v) (𝓝[Ici 0] τ0)
      (𝓝 (mulL2 (gaussM n τ0) (continuous_gaussM τ0) 1 (norm_gaussM_le hτ0) v)) := by
    apply tendsto_mulL2 _ _ _ _ _ _ _ _ 1 (Eventually.of_forall fun τ => norm_gaussM_le (hτm τ))
    intro ξ
    have hc : Continuous τm := continuous_id.max continuous_const
    have hg : Continuous (fun τ => gaussM n τ ξ) := by unfold gaussM; fun_prop
    have := ((hg.comp hc).tendsto τ0).mono_left (nhdsWithin_le_nhds (s := Ici 0))
    simpa [τm, Function.comp_def, max_eq_left (show (0:ℝ) ≤ τ0 from hτ0)] using this
  rw [ContinuousWithinAt, Eop_of_nonneg hτ0]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 ≤ τ)
  rw [Eop_of_nonneg hτ]
  simp only [τm, max_eq_left hτ]

/-- the L²-valued Duhamel integral `∫₀ᵗ S_{t-s} k(s) ds` -/
noncomputable def duhamelL2 (α : ℝ) (k : ℝ → L2) (t : ℝ) : L2 :=
  ∫ s in (0 : ℝ)..t, Sop n α (t - s) (k s)

lemma integral_sub_rpow_neg {α t : ℝ} (hα1 : α < 1) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) = t ^ (1 - α) / (1 - α) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (-α)) t, sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith))]
  rw [Real.zero_rpow (by linarith)]
  ring_nf

lemma intervalIntegrable_sub_rpow_neg {α t : ℝ} (hα1 : α < 1) :
    IntervalIntegrable (fun s => (t - s) ^ (-α)) volume 0 t := by
  have := (intervalIntegral.intervalIntegrable_rpow' (a := t) (b := 0) (r := -α)
    (by linarith)).comp_sub_left t
  simpa using this

lemma continuousOn_duhamel_integrand {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {k : ℝ → L2}
    (hk : Continuous k) : ContinuousOn (fun s => Sop n α (t - s) (k s)) (Iio t) := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  have h1 := continuousAt_Sop (n := n) hα0 hα1 (sub_pos.2 hs) (k s)
  exact h1.comp (f := fun s => (t - s, k s))
    ((continuous_const.sub continuous_id).prodMk hk).continuousAt

lemma norm_duhamel_integrand_le {α t s B : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {k : ℝ → L2}
    (hB : ∀ s, ‖k s‖ ≤ B) (hs0 : 0 ≤ s) (hst : s < t) :
    ‖Sop n α (t - s) (k s)‖ ≤ Real.exp t * B * (t - s) ^ (-α) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine (norm_Sop_le hα0 hα1 (sub_pos.2 hst) _).trans ?_
  have : Real.exp (t - s) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
  have h2 : 0 ≤ (t - s) ^ (-α) := Real.rpow_nonneg (by linarith) _
  calc Real.exp (t - s) * (t - s) ^ (-α) * ‖k s‖ ≤ Real.exp t * (t - s) ^ (-α) * B := by
        gcongr; exact hB s
    _ = _ := by ring

lemma intervalIntegrable_duhamel {α t B : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (ht : 0 ≤ t)
    {k : ℝ → L2} (hk : Continuous k) (hB : ∀ s, ‖k s‖ ≤ B) :
    IntervalIntegrable (fun s => Sop n α (t - s) (k s)) volume 0 t := by
  have hI : Set.uIoc (0 : ℝ) t = Ioc 0 t := uIoc_of_le ht
  refine IntervalIntegrable.mono_fun' (g := fun s => Real.exp t * B * (t - s) ^ (-α))
    ((intervalIntegrable_sub_rpow_neg hα1).const_mul _) ?_ ?_
  · rw [hI, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ((continuousOn_duhamel_integrand hα0 hα1.le hk).mono
      (fun s hs => (mem_Ioo.1 hs).2)).aestronglyMeasurable measurableSet_Ioo
  · rw [hI, EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [Measure.ae_ne volume t] with s hne hs
    exact norm_duhamel_integrand_le hα0 hα1.le hB (mem_Ioc.1 hs).1.le
      (lt_of_le_of_ne (mem_Ioc.1 hs).2 hne)

lemma norm_duhamelL2_le {α t B : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (ht : 0 ≤ t)
    {k : ℝ → L2} (hB : ∀ s, ‖k s‖ ≤ B) :
    ‖duhamelL2 α k t‖ ≤ Real.exp t * B * (t ^ (1 - α) / (1 - α)) := by
  unfold duhamelL2
  refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_
    ((intervalIntegrable_sub_rpow_neg hα1).const_mul (Real.exp t * B))).trans ?_
  · filter_upwards [Measure.ae_ne volume t] with s hne hs
    exact norm_duhamel_integrand_le hα0 hα1.le hB (mem_Ioc.1 hs).1.le
      (lt_of_le_of_ne (mem_Ioc.1 hs).2 hne)
  · rw [intervalIntegral.integral_const_mul, integral_sub_rpow_neg hα1 ht]

lemma duhamelL2_sub {α t B₁ B₂ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (ht : 0 ≤ t)
    {k₁ k₂ : ℝ → L2} (hk₁ : Continuous k₁) (hk₂ : Continuous k₂)
    (hB₁ : ∀ s, ‖k₁ s‖ ≤ B₁) (hB₂ : ∀ s, ‖k₂ s‖ ≤ B₂) :
    duhamelL2 α k₁ t - duhamelL2 α k₂ t = duhamelL2 α (fun s => k₁ s - k₂ s) t := by
  unfold duhamelL2
  rw [← intervalIntegral.integral_sub (intervalIntegrable_duhamel hα0 hα1 ht hk₁ hB₁)
    (intervalIntegrable_duhamel hα0 hα1 ht hk₂ hB₂)]
  congr 1; ext s
  rw [map_sub]

lemma duhamelL2_eq_setIntegral {α t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (k : ℝ → L2) :
    duhamelL2 α k t = ∫ τ in (0 : ℝ)..T, (Iic t).indicator (fun τ => Sop n α τ (k (t - τ))) τ := by
  unfold duhamelL2
  have e1 : ∫ s in (0 : ℝ)..t, Sop n α (t - s) (k s) =
      ∫ τ in (0 : ℝ)..t, Sop n α τ (k (t - τ)) := by
    have := intervalIntegral.integral_comp_sub_left (fun τ => Sop n α τ (k (t - τ))) t
      (a := 0) (b := t)
    simp only [sub_sub_cancel, sub_self, sub_zero] at this
    exact this
  rw [e1, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le (ht.trans htT),
    setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right htT]

lemma continuousOn_duhamelL2 {α T B : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {k : ℝ → L2}
    (hk : Continuous k) (hB : ∀ s, ‖k s‖ ≤ B) :
    ContinuousOn (duhamelL2 α k) (Icc 0 T) := by
  intro t0 ht0
  have hT : 0 ≤ T := ht0.1.trans ht0.2
  have hI : Set.uIoc (0 : ℝ) T = Ioc 0 T := uIoc_of_le hT
  set F : ℝ → ℝ → L2 := fun t => (Iic t).indicator (fun τ => Sop n α τ (k (t - τ)))
  have key : ContinuousWithinAt (fun t => ∫ τ in (0 : ℝ)..T, F t τ) (Icc 0 T) t0 := by
    apply intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun τ => Real.exp T * B * τ ^ (-α))
    · refine Eventually.of_forall fun t => ?_
      rw [hI]
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Iic
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro τ hτ
      apply ContinuousAt.continuousWithinAt
      exact (continuousAt_Sop (n := n) hα0 hα1.le (mem_Ioc.1 hτ).1 (k (t - τ))).comp
        (f := fun τ => (τ, k (t - τ)))
        ((continuous_id.prodMk (hk.comp (continuous_const.sub continuous_id))).continuousAt)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun τ hτ => ?_
      rw [hI] at hτ
      simp only [F, Set.indicator_apply, mem_Iic]
      split_ifs with h
      · refine (norm_Sop_le hα0 hα1.le (mem_Ioc.1 hτ).1 _).trans ?_
        have h1 : Real.exp τ ≤ Real.exp T := Real.exp_le_exp.2 (mem_Ioc.1 hτ).2
        have h2 : 0 ≤ τ ^ (-α) := Real.rpow_nonneg (mem_Ioc.1 hτ).1.le _
        calc Real.exp τ * τ ^ (-α) * ‖k (t - τ)‖ ≤ Real.exp T * τ ^ (-α) * B := by
              gcongr; exact hB _
          _ = _ := by ring
      · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
        rw [norm_zero]
        have := Real.rpow_nonneg (mem_Ioc.1 hτ).1.le (-α)
        positivity
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    · filter_upwards [Measure.ae_ne volume t0] with τ hne hτ
      apply ContinuousAt.continuousWithinAt
      rcases lt_or_gt_of_ne hne with h | h
      · -- τ < t0 : eventually `τ ≤ t`
        have hev : ∀ᶠ t in 𝓝 t0, F t τ = Sop n α τ (k (t - τ)) := by
          filter_upwards [Ioi_mem_nhds h] with t (ht : τ < t)
          simp [F, Set.indicator_apply, ht.le]
        refine ContinuousAt.congr ?_ (hev.mono fun t ht => ht.symm)
        exact ((Sop n α τ).continuous.comp (hk.comp (continuous_id.sub continuous_const))).continuousAt
      · have hev : ∀ᶠ t in 𝓝 t0, F t τ = 0 := by
          filter_upwards [Iio_mem_nhds h] with t (ht : t < τ)
          simp [F, Set.indicator_apply, not_le.2 ht]
        exact ContinuousAt.congr continuousAt_const (hev.mono fun t ht => ht.symm)
  refine key.congr (fun t ht => ?_) ?_
  · exact duhamelL2_eq_setIntegral ht.1 ht.2 k
  · exact duhamelL2_eq_setIntegral ht0.1 ht0.2 k

end HunterPDE.Semilinear

end

/-! ## Part: Phys -/
section

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

lemma integrable_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y => heatKernel n t (x - y)) :=
  (integrable_heatKernel ht).comp_sub_left x

lemma integral_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, heatKernel n t (x - y) = 1 := by
  rw [integral_sub_left_eq_self (heatKernel n t) volume x]; exact integral_heatKernel ht

lemma norm_heat_le_of_ae_bound {t M : ℝ} (ht : 0 < t) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ∀ᵐ y ∂volume, ‖h y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    ‖heatSemigroup (𝕜 := ℝ) n t h x‖ ≤ M := by
  rw [heatSemigroup_real_of_pos ht]
  calc ‖∫ y, heatKernel n t (x - y) * h y‖ ≤ ∫ y, heatKernel n t (x - y) * M :=
        norm_integral_le_of_norm_le ((integrable_heatKernel_sub ht x).mul_const M)
          (hb.mono fun y hy => by
            rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg ht _)]
            exact mul_le_mul_of_nonneg_left hy (heatKernel_nonneg ht _))
    _ = M := by rw [integral_mul_const, integral_heatKernel_sub ht x, one_mul]

lemma enorm_heat_le {t : ℝ} (ht : 0 < t) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖heatSemigroup (𝕜 := ℝ) n t h x‖ₑ ≤ eLpNorm h ⊤ volume := by
  by_cases htop : eLpNorm h ⊤ volume = ⊤
  · rw [htop]; exact le_top
  have hb : ∀ᵐ y ∂volume, ‖h y‖ ≤ (eLpNorm h ⊤ volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := h)] with y hy
    rw [← eLpNorm_exponent_top] at hy
    have := (ENNReal.toReal_le_toReal (by simp) htop).2 hy
    simpa using this
  have := norm_heat_le_of_ae_bound ht hb x
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖heatSemigroup (𝕜 := ℝ) n t h x‖
      ≤ ENNReal.ofReal (eLpNorm h ⊤ volume).toReal := ENNReal.ofReal_le_ofReal this
    _ = eLpNorm h ⊤ volume := ENNReal.ofReal_toReal htop

lemma integrable_heat_mul {t M : ℝ} (ht : 0 < t) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : AEStronglyMeasurable h volume) (hb : ∀ᵐ y ∂volume, ‖h y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y => heatKernel n t (x - y) * h y) :=
  (integrable_heatKernel_sub ht x).mul_bdd hm hb

lemma heat_sub {t Ma Mb : ℝ} (ht : 0 < t) {a b : EuclideanSpace ℝ (Fin n) → ℝ}
    (ham : AEStronglyMeasurable a volume) (hbm : AEStronglyMeasurable b volume)
    (ha : ∀ᵐ y ∂volume, ‖a y‖ ≤ Ma) (hb : ∀ᵐ y ∂volume, ‖b y‖ ≤ Mb)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatSemigroup (𝕜 := ℝ) n t (a - b) x =
      heatSemigroup (𝕜 := ℝ) n t a x - heatSemigroup (𝕜 := ℝ) n t b x := by
  rw [heatSemigroup_real_of_pos ht, heatSemigroup_real_of_pos ht, heatSemigroup_real_of_pos ht,
    ← integral_sub (integrable_heat_mul ht ham ha x) (integrable_heat_mul ht hbm hb x)]
  congr 1; ext y; simp only [Pi.sub_apply]; ring

/-- dominating Gaussian for heat kernels with times in `[τ0/2, 2τ0]` -/
lemma heatKernel_le_gauss {τ0 τ : ℝ} (hτ0 : 0 < τ0) (h1 : τ0 / 2 ≤ τ) (h2 : τ ≤ 2 * τ0)
    (y : EuclideanSpace ℝ (Fin n)) :
    heatKernel n τ y ≤ (4 * Real.pi * (τ0 / 2)) ^ (-(n : ℝ) / 2) *
      Real.exp (-(1 / (8 * τ0)) * ‖y‖ ^ 2) := by
  rw [heatKernel_eq]
  have hτ : 0 < τ := by linarith
  apply mul_le_mul
  · apply Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
    have : (0 : ℝ) ≤ n / 2 := by positivity
    linarith [neg_div 2 (n : ℝ)]
  · apply Real.exp_le_exp.2
    have hy := sq_nonneg ‖y‖
    have : 1 / (8 * τ0) ≤ 1 / (4 * τ) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    nlinarith
  · exact (Real.exp_pos _).le
  · positivity

lemma continuousAt_heatKernel_param {τ0 : ℝ} (hτ0 : 0 < τ0) (y : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun τ => heatKernel n τ y) τ0 := by
  unfold heatKernel
  apply ContinuousAt.mul
  · exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by positivity))
  · apply ContinuousAt.rexp
    apply ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)

/-- `L¹` continuity of the heat kernel in time -/
lemma tendsto_integral_abs_heatKernel_sub {τ0 : ℝ} (hτ0 : 0 < τ0) :
    Tendsto (fun τ => ∫ y, |heatKernel n τ y - heatKernel n τ0 y|) (𝓝 τ0) (𝓝 0) := by
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    (4 * Real.pi * (τ0 / 2)) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / (8 * τ0)) * ‖y‖ ^ 2)
  have hG : Integrable G := (integrable_gauss_real (by positivity)).const_mul _
  have hev : ∀ᶠ τ in 𝓝 τ0, τ0 / 2 < τ ∧ τ < 2 * τ0 := Ioo_mem_nhds (by linarith) (by linarith)
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝 τ0)
    (F := fun τ y => |heatKernel n τ y - heatKernel n τ0 y|) (f := fun _ => 0)
    (fun y => 2 * G y)
    (Eventually.of_forall fun τ => (((continuous_heatKernel τ).sub
      (continuous_heatKernel τ0)).abs).aestronglyMeasurable)
    (hev.mono fun τ hτ => Eventually.of_forall fun y => by
      have hτ' : 0 < τ := by linarith [hτ.1]
      rw [Real.norm_eq_abs, abs_abs]
      have a1 := heatKernel_le_gauss (n := n) hτ0 hτ.1.le hτ.2.le y
      have a2 := heatKernel_le_gauss (n := n) (τ := τ0) hτ0 (by linarith) (by linarith) y
      have b1 := heatKernel_nonneg (n := n) hτ' y
      have b2 := heatKernel_nonneg (n := n) hτ0 y
      show _ ≤ 2 * G y
      simp only [G]
      rw [abs_le]; constructor <;> linarith)
    (hG.const_mul 2)
    (Eventually.of_forall fun y => by
      have h1 := (continuousAt_heatKernel_param (n := n) hτ0 y).tendsto
      have h2 : Tendsto (fun τ => heatKernel n τ y - heatKernel n τ0 y) (𝓝 τ0)
          (𝓝 (heatKernel n τ0 y - heatKernel n τ0 y)) := h1.sub tendsto_const_nhds
      rw [sub_self] at h2
      simpa using h2.abs)
  simpa using this

/-- continuity in space of the heat semigroup applied to a bounded function -/
lemma continuous_heat {t M : ℝ} (ht : 0 < t) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : AEStronglyMeasurable h volume) (hb : ∀ᵐ y ∂volume, ‖h y‖ ≤ M) :
    Continuous (heatSemigroup (𝕜 := ℝ) n t h) := by
  rw [show heatSemigroup (𝕜 := ℝ) n t h = fun x => ∫ y, heatKernel n t (x - y) * h y from
    funext (heatSemigroup_real_of_pos ht h)]
  rw [continuous_iff_continuousAt]
  intro x0
  set c := (4 * Real.pi * t) ^ (-(n : ℝ) / 2)
  apply continuousAt_of_dominated (bound := fun y => c * Real.exp (1 / (4 * t)) *
    Real.exp (-(1 / (8 * t)) * ‖y - x0‖ ^ 2) * M)
  · exact Eventually.of_forall fun x => ((Continuous.aestronglyMeasurable (by
      have := continuous_heatKernel (n := n) t; fun_prop)).mul hm)
  · filter_upwards [Metric.ball_mem_nhds x0 one_pos] with x hx
    filter_upwards [hb] with y hy
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg ht _)]
    apply mul_le_mul _ hy (norm_nonneg _) (by positivity)
    rw [heatKernel_eq]
    show c * _ ≤ c * Real.exp _ * Real.exp _
    rw [mul_assoc c]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hx' : ‖x - x0‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have tri : ‖y - x0‖ ≤ ‖x - y‖ + ‖x - x0‖ := by
      calc ‖y - x0‖ = ‖(x - x0) - (x - y)‖ := by congr 1; abel
        _ ≤ ‖x - x0‖ + ‖x - y‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have h2 : ‖y - x0‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 := by
      nlinarith [norm_nonneg (x - x0), norm_nonneg (x - y), norm_nonneg (y - x0),
        sq_nonneg (‖x - y‖ - ‖x - x0‖)]
    have e1 : -(1 / (4 * t)) * ‖x - y‖ ^ 2 = -(‖x - y‖ ^ 2) / (4 * t) := by ring
    have e2 : 1 / (4 * t) + -(1 / (8 * t)) * ‖y - x0‖ ^ 2 = (2 - ‖y - x0‖ ^ 2) / (8 * t) := by
      field_simp; ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have hg := (integrable_gauss_real (n := n) (b := 1 / (8 * t)) (by positivity)).comp_sub_right x0
    exact (hg.const_mul (c * Real.exp (1 / (4 * t)))).mul_const M
  · exact Eventually.of_forall fun y => (Continuous.continuousAt (by
      have := continuous_heatKernel (n := n) t; fun_prop))

lemma eLpNorm_top_lt_of_ae_bound {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ M) : eLpNorm f ⊤ volume < ⊤ := by
  rw [eLpNorm_exponent_top]; exact eLpNormEssSup_lt_top_of_ae_bound hb

/-- continuity in the time parameter of the Duhamel integrand, pointwise in space -/
lemma continuousOn_heat_param {t M : ℝ} (h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hm : ∀ s ∈ Icc 0 t, AEStronglyMeasurable (h s) volume)
    (hb : ∀ s ∈ Icc 0 t, ∀ᵐ y ∂volume, ‖h s y‖ ≤ M)
    (hc : ∀ s0 ∈ Icc 0 t, Tendsto (fun s => eLpNorm (h s - h s0) ⊤ volume) (𝓝[Icc 0 t] s0) (𝓝 0))
    (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun s => heatSemigroup (𝕜 := ℝ) n (t - s) (h s) x) (Ico 0 t) := by
  intro s0 hs0
  have hs0' : s0 ∈ Icc 0 t := Ico_subset_Icc_self hs0
  have hτ0 : 0 < t - s0 := sub_pos.2 hs0.2
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ s in 𝓝[Ico 0 t] s0,
      ‖heatSemigroup (𝕜 := ℝ) n (t - s) (h s) x - heatSemigroup (𝕜 := ℝ) n (t - s0) (h s0) x‖ ≤
        (eLpNorm (h s - h s0) ⊤ volume).toReal +
          M * ∫ y, |heatKernel n (t - s) y - heatKernel n (t - s0) y| := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ∈ Icc 0 t := Ico_subset_Icc_self hs
    have hτ : 0 < t - s := sub_pos.2 hs.2
    have hbs0 := hb s0 hs0'
    have e1 : heatSemigroup (𝕜 := ℝ) n (t - s) (h s) x - heatSemigroup (𝕜 := ℝ) n (t - s0) (h s0) x =
        heatSemigroup (𝕜 := ℝ) n (t - s) (h s - h s0) x +
          (heatSemigroup (𝕜 := ℝ) n (t - s) (h s0) x - heatSemigroup (𝕜 := ℝ) n (t - s0) (h s0) x) := by
      rw [heat_sub hτ (hm s hs') (hm s0 hs0') (hb s hs') hbs0]; ring
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hfin : eLpNorm (h s - h s0) ⊤ volume ≠ ⊤ := by
        apply (eLpNorm_top_lt_of_ae_bound (M := M + M) _).ne
        filter_upwards [hb s hs', hbs0] with y h1 h2
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      have := enorm_heat_le hτ (h s - h s0) x
      rw [← ofReal_norm] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 this
    · rw [heatSemigroup_real_of_pos hτ, heatSemigroup_real_of_pos hτ0,
        ← integral_sub (integrable_heat_mul hτ (hm s0 hs0') hbs0 x)
          (integrable_heat_mul hτ0 (hm s0 hs0') hbs0 x)]
      have hM : ∀ᵐ y ∂volume, ‖(heatKernel n (t - s) (x - y) - heatKernel n (t - s0) (x - y)) *
          h s0 y‖ ≤ |heatKernel n (t - s) (x - y) - heatKernel n (t - s0) (x - y)| * M :=
        hbs0.mono fun y hy => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
      have hint : Integrable (fun y => |heatKernel n (t - s) (x - y) -
          heatKernel n (t - s0) (x - y)| * M) :=
        (((integrable_heatKernel_sub hτ x).sub (integrable_heatKernel_sub hτ0 x)).abs).mul_const M
      calc ‖∫ y, (heatKernel n (t - s) (x - y) * h s0 y - heatKernel n (t - s0) (x - y) * h s0 y)‖
          = ‖∫ y, (heatKernel n (t - s) (x - y) - heatKernel n (t - s0) (x - y)) * h s0 y‖ := by
            congr 2; ext y; ring
        _ ≤ ∫ y, |heatKernel n (t - s) (x - y) - heatKernel n (t - s0) (x - y)| * M :=
            norm_integral_le_of_norm_le hint hM
        _ = M * ∫ y, |heatKernel n (t - s) y - heatKernel n (t - s0) y| := by
            rw [integral_mul_const, mul_comm]
            congr 1
            exact integral_sub_left_eq_self
              (fun y => |heatKernel n (t - s) y - heatKernel n (t - s0) y|) volume x
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
  have t1 : Tendsto (fun s => (eLpNorm (h s - h s0) ⊤ volume).toReal) (𝓝[Ico 0 t] s0) (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((hc s0 hs0').mono_left (nhdsWithin_mono _ Ico_subset_Icc_self))
    rw [ENNReal.toReal_zero] at this
    exact this
  have t2 : Tendsto (fun s => M * ∫ y, |heatKernel n (t - s) y - heatKernel n (t - s0) y|)
      (𝓝[Ico 0 t] s0) (𝓝 (M * 0)) := by
    apply Tendsto.const_mul
    have hcomp : Tendsto (fun s => t - s) (𝓝[Ico 0 t] s0) (𝓝 (t - s0)) :=
      ((continuous_const.sub continuous_id).tendsto s0).mono_left nhdsWithin_le_nhds
    exact (tendsto_integral_abs_heatKernel_sub (n := n) hτ0).comp hcomp
  simpa using t1.add t2

/-- joint measurability (Carathéodory) of the Duhamel integrand -/
lemma stronglyMeasurable_heat_param {t M : ℝ} (h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hm : ∀ s ∈ Icc 0 t, AEStronglyMeasurable (h s) volume)
    (hb : ∀ s ∈ Icc 0 t, ∀ᵐ y ∂volume, ‖h s y‖ ≤ M)
    (hc : ∀ s0 ∈ Icc 0 t, Tendsto (fun s => eLpNorm (h s - h s0) ⊤ volume) (𝓝[Icc 0 t] s0) (𝓝 0)) :
    StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      (Ico 0 t).indicator (fun s => heatSemigroup (𝕜 := ℝ) n (t - s) (h s) p.2) p.1) := by
  classical
  set u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x s => (Ico 0 t).indicator (fun s => heatSemigroup (𝕜 := ℝ) n (t - s) (h s) x) s
  have hu_cont : ∀ s, Continuous (fun x => u x s) := by
    intro s
    by_cases hs : s ∈ Ico 0 t
    · simp only [u, Set.indicator_of_mem hs]
      exact continuous_heat (sub_pos.2 hs.2) (hm s (Ico_subset_Icc_self hs))
        (hb s (Ico_subset_Icc_self hs))
    · simp only [u, Set.indicator_of_notMem hs]
      exact continuous_const
  have hu_meas : ∀ x, StronglyMeasurable (u x) := by
    intro x
    have : u x = (Ico 0 t).piecewise (fun s => heatSemigroup (𝕜 := ℝ) n (t - s) (h s) x) 0 := by
      ext s; simp [u, Set.indicator_apply, Set.piecewise]
    rw [this]
    exact (ContinuousOn.measurable_piecewise (continuousOn_heat_param h hm hb hc x)
      continuousOn_const measurableSet_Ico).stronglyMeasurable
  have := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hu_cont hu_meas
  exact this.comp_measurable measurable_swap

/-- An `L²`-valued interval integral agrees a.e. with the pointwise integral of a jointly
measurable bounded representative. -/
theorem intervalIntegral_Lp_ae_eq {t : ℝ} (ht : 0 ≤ t)
    (G : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hG : IntervalIntegrable G volume 0 t) (K : ℝ × EuclideanSpace ℝ (Fin n) → ℂ)
    (hK : AEStronglyMeasurable K ((volume.restrict (Ioc 0 t)).prod volume)) (B : ℝ)
    (hKb : ∀ p, ‖K p‖ ≤ B)
    (hGK : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), (G s : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x => K (s, x)) :
    ((∫ s in (0 : ℝ)..t, G s : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun x => ∫ s in (0 : ℝ)..t, K (s, x) := by
  set μs : Measure ℝ := volume.restrict (Ioc 0 t)
  have : IsFiniteMeasure μs := isFiniteMeasure_restrict.2 (by simp)
  have hRm : AEStronglyMeasurable (fun x => ∫ s, K (s, x) ∂μs) volume :=
    hK.prod_swap.integral_prod_right'
  have hRb : ∀ x, ‖∫ s, K (s, x) ∂μs‖ ≤ B * μs.real univ := by
    intro x
    have := norm_integral_le_of_norm_le_const (μ := μs) (Eventually.of_forall fun s => hKb (s, x))
    linarith
  have h1 := (Lp.memLp (∫ s in (0 : ℝ)..t, G s)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h2 : LocallyIntegrable (fun x => ∫ s, K (s, x) ∂μs) volume :=
    (memLp_top_of_bound hRm _ (Eventually.of_forall hRb)).locallyIntegrable le_top
  have key := ae_eq_of_integral_contDiff_smul_eq h1 h2 (fun g hg hgc => by
    have hψc : Continuous (fun x => (g x : ℂ)) := Complex.continuous_ofReal.comp hg.continuous
    have hψs : HasCompactSupport (fun x => (g x : ℂ)) :=
      hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    have hψ2 : MemLp (fun x => (g x : ℂ)) 2 volume := hψc.memLp_of_hasCompactSupport hψs
    have hψ1 : Integrable (fun x => (g x : ℂ)) := hψc.integrable_of_hasCompactSupport hψs
    set ψL := hψ2.toLp (fun x => (g x : ℂ))
    have e1 : ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        ∫ x, g x • (F : EuclideanSpace ℝ (Fin n) → ℂ) x = inner ℂ ψL F := by
      intro F
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hψ2.coeFn_toLp] with x hx
      rw [hx]
      simp [RCLike.inner_apply, Complex.real_smul, mul_comm]
    rw [e1]
    have e3 := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℂ ψL) hG
    simp only [innerSL_apply_apply] at e3
    rw [← e3]
    rw [intervalIntegral.integral_of_le ht]
    have e2 : ∀ᵐ s ∂μs, inner ℂ ψL (G s) = ∫ x, (g x : ℂ) * K (s, x) := by
      filter_upwards [hGK] with s hs
      rw [← e1]
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [hx, Complex.real_smul]
    rw [integral_congr_ae e2]
    have hfi : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (g p.2 : ℂ) * K p)
        (μs.prod volume) := by
      refine Integrable.mono' ((integrable_const B).mul_prod hψ1.norm) ?_ ?_
      · exact (hψc.comp continuous_snd).aestronglyMeasurable.mul hK
      · refine Eventually.of_forall fun p => ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hKb p) (norm_nonneg _)
    rw [integral_integral_swap (f := fun s x => (g x : ℂ) * K (s, x)) hfi]
    congr 1; ext x
    rw [integral_const_mul, Complex.real_smul])
  refine Filter.EventuallyEq.trans key (Eventually.of_forall fun x => ?_)
  simp only
  rw [intervalIntegral.integral_of_le ht]

end HunterPDE.Semilinear

end

/-! ## Part: Common -/
section

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform ContDiff Topology

namespace HunterPDE.Semilinear

variable {n : ℕ}

lemma eLpNorm_top_ofReal (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eLpNorm (fun x => (f x : ℂ)) ⊤ volume = eLpNorm f ⊤ volume :=
  eLpNorm_congr_norm_ae (Eventually.of_forall fun x => by simp)

lemma eLpNorm_top_le_hsNormReal {s : ℝ} (hs : (n : ℝ) / 2 < s) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eLpNorm f ⊤ volume ≤ eLpNorm (wneg n s) 2 volume * hsNormReal n s f := by
  rw [← eLpNorm_top_ofReal]; exact eLpNorm_top_le_hsNorm hs _

lemma ae_norm_le_of_eLpNorm_top_le' {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm f ⊤ volume ≤ ENNReal.ofReal M) : ∀ᵐ x ∂volume, ‖f x‖ ≤ M := by
  filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := f)] with x hx
  rw [eLpNorm_exponent_top] at h
  have := hx.trans h
  rw [← ofReal_norm] at this
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 this

lemma memLp_of_hsNormReal_lt_top {s : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : hsNormReal n s f < ⊤) : MemLp (fun x => (f x : ℂ)) 2 volume := by
  by_contra h
  rw [hsNormReal, hsNorm_of_not_memLp n s _ h] at hf
  exact lt_irrefl _ hf

lemma aestronglyMeasurable_of_hsNormReal_lt_top {s : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : hsNormReal n s f < ⊤) : AEStronglyMeasurable f volume := by
  have := (memLp_of_hsNormReal_lt_top hf).1
  have h2 := Complex.continuous_re.comp_aestronglyMeasurable this
  simpa using h2

lemma toReal_sub_le_of_triangle {a b c : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (h1 : a ≤ c + b) (h2 : b ≤ c + a) : |a.toReal - b.toReal| ≤ c.toReal := by
  have e1 : a.toReal ≤ c.toReal + b.toReal := by
    rw [← ENNReal.toReal_add hc hb]; exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hc, hb⟩) h1
  have e2 : b.toReal ≤ c.toReal + a.toReal := by
    rw [← ENNReal.toReal_add hc ha]; exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hc, ha⟩) h2
  rw [abs_le]; constructor <;> linarith

/-- a continuous `Hˢ`-valued curve is bounded on `[0,T]` -/
lemma bounded_of_isContinuousHs {s T : ℝ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : IsContinuousHs n s T u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, hsNormReal n s (u t) ≤ ENNReal.ofReal K := by
  set f : ℝ → ℝ := fun t => (hsNormReal n s (u t)).toReal
  have hf : ContinuousOn f (Icc 0 T) := by
    intro t ht
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ᶠ τ in 𝓝[Icc 0 T] t, ‖f τ - f t‖ ≤ (hsNormReal n s (u τ - u t)).toReal := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have ha := (hu.1 τ hτ).ne
      have hb' := (hu.1 t ht).ne
      have hc : hsNormReal n s (u τ - u t) ≠ ⊤ :=
        ((hsNormReal_sub_le n s _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hu.1 τ hτ, hu.1 t ht⟩)).ne
      rw [Real.norm_eq_abs]
      apply toReal_sub_le_of_triangle ha hb' hc
      · have := hsNormReal_add_le n s (u τ - u t) (u t)
        simpa using this
      · have := hsNormReal_add_le n s (-(u τ - u t)) (u τ)
        rw [hsNormReal_neg] at this
        simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu.2 t ht)
    rw [ENNReal.toReal_zero] at this
    exact this
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  rw [← ENNReal.ofReal_toReal (hu.1 t ht).ne]
  apply ENNReal.ofReal_le_ofReal
  have := hC t ht
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-- `L^∞` bounds and continuity of an `H^{2α}`-continuous curve, `α > n/4` -/
lemma linfty_of_isContinuousHs {α T : ℝ} (hα : (n : ℝ) / 4 < α)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (hu : IsContinuousHs n (2 * α) T u) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume, ‖u t y‖ ≤ M) ∧
      ∀ t0 ∈ Icc 0 T, Tendsto (fun t => eLpNorm (u t - u t0) ⊤ volume) (𝓝[Icc 0 T] t0) (𝓝 0) := by
  have hs : (n : ℝ) / 2 < 2 * α := by linarith
  obtain ⟨K, hK0, hK⟩ := bounded_of_isContinuousHs u hu
  have hwfin : eLpNorm (wneg n (2 * α)) 2 volume ≠ ⊤ := (memLp_wneg hs).2.ne
  set Cw := (eLpNorm (wneg n (2 * α)) 2 volume).toReal
  refine ⟨Cw * K, by positivity, fun t ht => ?_, fun t0 ht0 => ?_⟩
  · apply ae_norm_le_of_eLpNorm_top_le' (by positivity)
    refine (eLpNorm_top_le_hsNormReal hs _).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hwfin]
    gcongr
    exact hK t ht
  · have hup := ENNReal.Tendsto.const_mul (hu.2 t0 ht0) (Or.inr hwfin)
    rw [mul_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => zero_le) (fun t => eLpNorm_top_le_hsNormReal hs _)

/-! ### The nonlinearity in `L^∞` -/

lemma nemytskii_apply (lam gam : ℝ) (m : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : nemytskii lam gam m h x = lam * h x - gam * h x ^ m := rfl

lemma aestronglyMeasurable_nemytskii (lam gam : ℝ) (m : ℕ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (nemytskii lam gam m h) volume :=
  (hh.const_mul lam).sub ((hh.pow m).const_mul gam)

lemma nemytskii_ae_bound (lam gam : ℝ) {m : ℕ} (hm : 1 ≤ m) {M : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hb : ∀ᵐ y ∂volume, ‖h y‖ ≤ M) :
    ∀ᵐ y ∂volume, ‖nemytskii lam gam m h y‖ ≤ Lcst lam gam m M * M := by
  filter_upwards [hb] with y hy
  rw [Real.norm_eq_abs] at hy ⊢
  have hM : 0 ≤ M := (abs_nonneg _).trans hy
  refine (nem_pt_bound lam gam hm hy).trans ?_
  exact mul_le_mul_of_nonneg_left hy (Lcst_nonneg lam gam m hM)

lemma eLpNorm_nemytskii_sub_le (lam gam : ℝ) (m : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {a b : EuclideanSpace ℝ (Fin n) → ℝ} (ha : ∀ᵐ y ∂volume, ‖a y‖ ≤ M)
    (hb : ∀ᵐ y ∂volume, ‖b y‖ ≤ M) :
    eLpNorm (nemytskii lam gam m a - nemytskii lam gam m b) ⊤ volume ≤
      ENNReal.ofReal (Lcst lam gam m M) * eLpNorm (a - b) ⊤ volume := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  filter_upwards [ha, hb] with y h1 h2
  rw [Real.norm_eq_abs] at h1 h2
  simp only [Pi.sub_apply, nemytskii_apply, Real.norm_eq_abs]
  exact nem_pt_lip lam gam h1 h2

end HunterPDE.Semilinear

end

/-! ## Part: Unique -/
section

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform ContDiff Topology Nat

namespace HunterPDE.Semilinear

variable {n : ℕ}

lemma intervalIntegrable_heat_param {t M : ℝ} (ht : 0 ≤ t) (h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hm : ∀ s ∈ Icc 0 t, AEStronglyMeasurable (h s) volume)
    (hb : ∀ s ∈ Icc 0 t, ∀ᵐ y ∂volume, ‖h s y‖ ≤ M)
    (hc : ∀ s0 ∈ Icc 0 t, Tendsto (fun s => eLpNorm (h s - h s0) ⊤ volume) (𝓝[Icc 0 t] s0) (𝓝 0))
    (x : EuclideanSpace ℝ (Fin n)) :
    IntervalIntegrable (fun s => heatSemigroup (𝕜 := ℝ) n (t - s) (h s) x) volume 0 t := by
  have hI : Set.uIoc (0 : ℝ) t = Ioc 0 t := uIoc_of_le ht
  refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const ?_ ?_
  · rw [hI, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ((continuousOn_heat_param h hm hb hc x).mono Ioo_subset_Ico_self).aestronglyMeasurable
      measurableSet_Ioo
  · rw [hI, EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [Measure.ae_ne volume t] with s hne hs
    have hs' : s ∈ Icc 0 t := Ioc_subset_Icc_self hs
    exact norm_heat_le_of_ae_bound (sub_pos.2 (lt_of_le_of_ne hs.2 hne)) (hb s hs') x

lemma lintegral_pow_div_factorial {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) (k : ℕ) :
    ∫⁻ s in Ioc 0 t, ENNReal.ofReal ((L * s) ^ k / k !) =
      ENNReal.ofReal (L ^ k * t ^ (k + 1) / (k + 1)!) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← intervalIntegral.integral_of_le ht]
    simp_rw [mul_pow, mul_div_assoc]
    rw [intervalIntegral.integral_const_mul]
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, integral_pow]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · exact (Continuous.integrableOn_Ioc (by fun_prop))
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs => by
      have : 0 ≤ s := hs.1.le
      positivity

/-- **uniqueness of mild solutions** -/
theorem mild_unique {α T : ℝ} (hα : (n : ℝ) / 4 < α) (lam gam : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : IsMildSolution n α lam gam m g T u) (hv : IsMildSolution n α lam gam m g T v) :
    ∀ t ∈ Icc (0 : ℝ) T, u t =ᵐ[volume] v t := by
  obtain ⟨Mu, hMu0, hMub, hMuc⟩ := linfty_of_isContinuousHs hα u hu.1
  obtain ⟨Mv, hMv0, hMvb, hMvc⟩ := linfty_of_isContinuousHs hα v hv.1
  set M := max Mu Mv
  have hM0 : 0 ≤ M := le_max_of_le_left hMu0
  have hub : ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume, ‖u t y‖ ≤ M := fun t ht =>
    (hMub t ht).mono fun y hy => hy.trans (le_max_left _ _)
  have hvb : ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume, ‖v t y‖ ≤ M := fun t ht =>
    (hMvb t ht).mono fun y hy => hy.trans (le_max_right _ _)
  set L := Lcst lam gam m M
  have hL0 : 0 ≤ L := Lcst_nonneg lam gam m hM0
  have hum : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) volume := fun t ht =>
    aestronglyMeasurable_of_hsNormReal_lt_top (hu.1.1 t ht)
  have hvm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (v t) volume := fun t ht =>
    aestronglyMeasurable_of_hsNormReal_lt_top (hv.1.1 t ht)
  -- continuity in `L^∞` of the nonlinear terms
  have hnc : ∀ w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ, (∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume, ‖w t y‖ ≤ M) →
      (∀ t0 ∈ Icc 0 T, Tendsto (fun t => eLpNorm (w t - w t0) ⊤ volume) (𝓝[Icc 0 T] t0) (𝓝 0)) →
      ∀ t ∈ Icc 0 T, ∀ s0 ∈ Icc 0 t, Tendsto (fun s => eLpNorm (nemytskii lam gam m (w s) -
        nemytskii lam gam m (w s0)) ⊤ volume) (𝓝[Icc 0 t] s0) (𝓝 0) := by
    intro w hwb hwc t ht s0 hs0
    have hs0' : s0 ∈ Icc 0 T := ⟨hs0.1, hs0.2.trans ht.2⟩
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have h1 := ENNReal.Tendsto.const_mul ((hwc s0 hs0').mono_left (nhdsWithin_mono _ hsub))
      (Or.inr (ENNReal.ofReal_ne_top (r := L)))
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact eLpNorm_nemytskii_sub_le lam gam m hM0 (hwb s (hsub hs)) (hwb s0 hs0')
  set ph : ℝ → ℝ≥0∞ := fun t => eLpNorm (u t - v t) ⊤ volume
  -- the integral inequality
  have key : ∀ t ∈ Icc 0 T, ph t ≤ ENNReal.ofReal L * ∫⁻ s in Ioc 0 t, ph s := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hIu := intervalIntegrable_heat_param ht.1 (fun s => nemytskii lam gam m (u s))
      (fun s hs => aestronglyMeasurable_nemytskii lam gam m (hum s (hsub hs)))
      (fun s hs => nemytskii_ae_bound lam gam hm (hub s (hsub hs)))
      (hnc u hub hMuc t ht)
    have hIv := intervalIntegrable_heat_param ht.1 (fun s => nemytskii lam gam m (v s))
      (fun s hs => aestronglyMeasurable_nemytskii lam gam m (hvm s (hsub hs)))
      (fun s hs => nemytskii_ae_bound lam gam hm (hvb s (hsub hs)))
      (hnc v hvb hMvc t ht)
    have hpt : ∀ x, ‖duhamelMap n lam gam m g u t x - duhamelMap n lam gam m g v t x‖ₑ ≤
        ENNReal.ofReal L * ∫⁻ s in Ioc 0 t, ph s := by
      intro x
      simp only [duhamelMap]
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hIu x) (hIv x),
        intervalIntegral.integral_of_le ht.1]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [Measure.ae_ne volume t] with s hne hs
      have hs' : s ∈ Icc 0 T := hsub (Ioc_subset_Icc_self hs)
      have hτ : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hs.2 hne)
      rw [← heat_sub hτ (aestronglyMeasurable_nemytskii lam gam m (hum s hs'))
        (aestronglyMeasurable_nemytskii lam gam m (hvm s hs'))
        (nemytskii_ae_bound lam gam hm (hub s hs')) (nemytskii_ae_bound lam gam hm (hvb s hs'))]
      exact (enorm_heat_le hτ _ x).trans
        (eLpNorm_nemytskii_sub_le lam gam m hM0 (hub s hs') (hvb s hs'))
    have hae : u t - v t =ᵐ[volume]
        duhamelMap n lam gam m g u t - duhamelMap n lam gam m g v t := by
      filter_upwards [hu.2 t ht, hv.2 t ht] with x h1 h2
      simp only [Pi.sub_apply, h1, h2]
    show eLpNorm (u t - v t) ⊤ volume ≤ _
    rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall hpt)
  -- iteration
  have iter : ∀ k : ℕ, ∀ t ∈ Icc 0 T,
      ph t ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal ((L * t) ^ k / k !) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one, mul_one]
      show eLpNorm (u t - v t) ⊤ volume ≤ _
      rw [eLpNorm_exponent_top]
      apply eLpNormEssSup_le_of_ae_bound
      filter_upwards [hub t ht, hvb t ht] with y h1 h2
      rw [Pi.sub_apply]
      linarith [norm_sub_le (u t y) (v t y)]
    | succ k ih =>
      intro t ht
      refine (key t ht).trans ?_
      calc ENNReal.ofReal L * ∫⁻ s in Ioc 0 t, ph s
          ≤ ENNReal.ofReal L * ∫⁻ s in Ioc 0 t,
              ENNReal.ofReal (2 * M) * ENNReal.ofReal ((L * s) ^ k / k !) := by
            refine mul_le_mul' le_rfl ?_
            apply lintegral_mono_ae
            rw [ae_restrict_iff' measurableSet_Ioc]
            exact Eventually.of_forall fun s hs =>
              ih s ⟨hs.1.le, hs.2.trans ht.2⟩
        _ = ENNReal.ofReal (2 * M) * ENNReal.ofReal ((L * t) ^ (k + 1) / (k + 1)!) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_pow_div_factorial hL0 ht.1 k, ← mul_assoc, mul_comm (ENNReal.ofReal L),
              mul_assoc, ← ENNReal.ofReal_mul hL0]
            congr 2
            ring
  intro t ht
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * M) * ENNReal.ofReal ((L * t) ^ k / k !))
      atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (FloorSemiring.tendsto_pow_div_factorial_atTop (L * t))
    rw [ENNReal.ofReal_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := 2 * M)))
    rwa [mul_zero] at h2
  have hph : ph t = 0 := le_antisymm (ge_of_tendsto' hlim (fun k => iter k t ht)) zero_le
  have := (eLpNorm_eq_zero_iff ((hum t ht).sub (hvm t ht)) (by simp)).1 hph
  filter_upwards [this] with x hx
  simpa [sub_eq_zero] using hx

end HunterPDE.Semilinear

end

/-! ## Part: Exist -/
section

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform ContDiff Topology NNReal

namespace HunterPDE.Semilinear

variable {n : ℕ}

/-- the embedding constant `‖w^{-α}‖_{L²}` -/
noncomputable def Cw (n : ℕ) (α : ℝ) : ℝ := (eLpNorm (wneg n (2 * α)) 2 volume).toReal

lemma Cw_nonneg (α : ℝ) : 0 ≤ Cw n α := ENNReal.toReal_nonneg

lemma eLpNorm_Lp_eq (W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    eLpNorm W 2 volume = ENNReal.ofReal ‖W‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top W)]

lemma ae_bound_Pop {α : ℝ} (hα : (n : ℝ) / 4 < α)
    (W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∀ᵐ x ∂volume, ‖(Pop n α W : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ≤ Cw n α * ‖W‖ := by
  apply ae_norm_le_of_eLpNorm_top_le (by have := Cw_nonneg (n := n) α; positivity)
  refine (eLpNorm_top_Pop_le hα W).trans (le_of_eq ?_)
  have hs : (n : ℝ) / 2 < 2 * α := by linarith
  rw [eLpNorm_Lp_eq, ENNReal.ofReal_mul (Cw_nonneg α), Cw,
    ENNReal.ofReal_toReal (memLp_wneg hs).2.ne]

/-- the nonlinearity on the Fourier side, `Ñ(W) = 𝓕 F(P W)` -/
noncomputable def Nhat (n : ℕ) (α lam gam : ℝ) (m : ℕ)
    (W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  FT n (Nop lam gam m (Pop n α W))

lemma norm_Nhat_sub_le {α : ℝ} (hα : (n : ℝ) / 4 < α) (lam gam : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} {W₁ W₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (h₁ : ‖W₁‖ ≤ r) (h₂ : ‖W₂‖ ≤ r) :
    ‖Nhat n α lam gam m W₁ - Nhat n α lam gam m W₂‖ ≤
      Lcst lam gam m (Cw n α * r) * ‖W₁ - W₂‖ := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
  unfold Nhat
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  have b1 := (ae_bound_Pop hα W₁).mono fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_left h₁ (Cw_nonneg α))
  have b2 := (ae_bound_Pop hα W₂).mono fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_left h₂ (Cw_nonneg α))
  refine (norm_Nop_sub_le lam gam hm _ _ b1 b2).trans ?_
  have hr : 0 ≤ r := (norm_nonneg _).trans h₁
  gcongr
  · exact Lcst_nonneg lam gam m (by have := Cw_nonneg (n := n) α; positivity)
  · rw [← map_sub]; exact norm_Pop_le hα0 _

lemma norm_Nhat_le {α : ℝ} (hα : (n : ℝ) / 4 < α) (lam gam : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} {W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (h : ‖W‖ ≤ r) :
    ‖Nhat n α lam gam m W‖ ≤ Lcst lam gam m (Cw n α * r) * ‖W‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h
  have := norm_Nhat_sub_le hα lam gam hm (W₁ := W) (W₂ := 0) h (by simpa using hr)
  have h0 : Nhat n α lam gam m 0 = 0 := by
    have hN := norm_Nop_le lam gam hm (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (M := 0) ((Lp.coeFn_zero ℂ 2 volume).mono fun x hx => by rw [hx]; simp)
    rw [norm_zero, mul_zero] at hN
    have hN0 : Nop lam gam m (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) = 0 :=
      norm_le_zero_iff.1 hN
    simp [Nhat, hN0]
  rwa [h0, sub_zero, sub_zero] at this

lemma continuous_Nhat {α : ℝ} (hα : (n : ℝ) / 4 < α) (lam gam : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (Nhat n α lam gam m) := by
  rw [continuous_iff_continuousAt]
  intro W0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set r := ‖W0‖ + 1
  have hb : ∀ᶠ W in 𝓝 W0, ‖Nhat n α lam gam m W - Nhat n α lam gam m W0‖ ≤
      Lcst lam gam m (Cw n α * r) * ‖W - W0‖ := by
    filter_upwards [Metric.ball_mem_nhds W0 one_pos] with W hW
    rw [Metric.mem_ball, dist_eq_norm] at hW
    apply norm_Nhat_sub_le hα lam gam hm
    · calc ‖W‖ = ‖(W - W0) + W0‖ := by rw [sub_add_cancel]
        _ ≤ ‖W - W0‖ + ‖W0‖ := norm_add_le _ _
        _ ≤ r := by simp only [r]; linarith
    · simp [r]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
  have : Tendsto (fun W => ‖W - W0‖) (𝓝 W0) (𝓝 0) := by
    rw [← tendsto_iff_norm_sub_tendsto_zero]; exact tendsto_id
  simpa using this.const_mul (Lcst lam gam m (Cw n α * r))

/-! ### The fixed-point map -/

section PhiSection

variable {α lam gam : ℝ} {m : ℕ} {T : ℝ}

/-- the forcing term `s ↦ Ñ(V(s))` (constant extension outside `[0,T]`) -/
noncomputable def kfun (n : ℕ) (α lam gam : ℝ) (m : ℕ) (hT : 0 ≤ T)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) (s : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Nhat n α lam gam m (IccExtend hT V s)

lemma norm_IccExtend_le (hT : 0 ≤ T)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) (s : ℝ) :
    ‖IccExtend hT V s‖ ≤ ‖V‖ := by
  rw [IccExtend_apply]; exact V.norm_coe_le_norm _

lemma continuous_kfun (hα : (n : ℝ) / 4 < α) (hm : 1 ≤ m) (hT : 0 ≤ T)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    Continuous (kfun n α lam gam m hT V) :=
  (continuous_Nhat hα lam gam hm).comp V.continuous.Icc_extend'

lemma norm_kfun_le (hα : (n : ℝ) / 4 < α) (hm : 1 ≤ m) (hT : 0 ≤ T) {r : ℝ}
    {V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))} (hV : ‖V‖ ≤ r)
    (s : ℝ) : ‖kfun n α lam gam m hT V s‖ ≤ Lcst lam gam m (Cw n α * r) * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hV
  refine (norm_Nhat_le hα lam gam hm ((norm_IccExtend_le hT V s).trans hV)).trans ?_
  exact mul_le_mul_of_nonneg_left ((norm_IccExtend_le hT V s).trans hV)
    (Lcst_nonneg lam gam m (by have := Cw_nonneg (n := n) α; positivity))

lemma norm_kfun_sub_le (hα : (n : ℝ) / 4 < α) (hm : 1 ≤ m) (hT : 0 ≤ T) {r : ℝ}
    {V₁ V₂ : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (h₁ : ‖V₁‖ ≤ r) (h₂ : ‖V₂‖ ≤ r) (s : ℝ) :
    ‖kfun n α lam gam m hT V₁ s - kfun n α lam gam m hT V₂ s‖ ≤
      Lcst lam gam m (Cw n α * r) * ‖V₁ - V₂‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h₁
  refine (norm_Nhat_sub_le hα lam gam hm ((norm_IccExtend_le hT V₁ s).trans h₁)
    ((norm_IccExtend_le hT V₂ s).trans h₂)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Lcst_nonneg lam gam m (by
    have := Cw_nonneg (n := n) α; positivity))
  rw [IccExtend_apply, IccExtend_apply, ← ContinuousMap.sub_apply]
  exact (V₁ - V₂).norm_coe_le_norm _

/-- the map `Φ` of (5.40) on the Fourier side -/
noncomputable def PhiMap (hα : (n : ℝ) / 4 < α) (hα1 : α < 1) (hm : 1 ≤ m) (hT : 0 ≤ T)
    (Ghat : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) where
  toFun t := Eop n t Ghat + duhamelL2 α (kfun n α lam gam m hT V) t
  continuous_toFun := by
    have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
    apply Continuous.add
    · exact (continuousOn_Eop_apply Ghat).comp_continuous continuous_subtype_val
        (fun t => t.2.1)
    · exact (continuousOn_duhamelL2 hα0 hα1 (continuous_kfun hα hm hT V)
        (norm_kfun_le hα hm hT le_rfl)).comp_continuous continuous_subtype_val (fun t => t.2)

lemma PhiMap_apply (hα : (n : ℝ) / 4 < α) (hα1 : α < 1) (hm : 1 ≤ m) (hT : 0 ≤ T)
    (Ghat : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) (t : Icc (0 : ℝ) T) :
    PhiMap (lam := lam) (gam := gam) hα hα1 hm hT Ghat V t =
      Eop n t Ghat + duhamelL2 α (kfun n α lam gam m hT V) t := rfl

lemma duhamel_factor_mono {α t T : ℝ} (hα1 : α < 1) (ht : 0 ≤ t) (htT : t ≤ T) :
    Real.exp t * (t ^ (1 - α) / (1 - α)) ≤ Real.exp T * (T ^ (1 - α) / (1 - α)) := by
  have h1 : 0 < 1 - α := by linarith
  gcongr

lemma norm_PhiMap_le (hα : (n : ℝ) / 4 < α) (hα1 : α < 1) (hm : 1 ≤ m) (hT : 0 ≤ T)
    (Ghat : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {r : ℝ}
    {V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))} (hV : ‖V‖ ≤ r) :
    ‖PhiMap (lam := lam) (gam := gam) hα hα1 hm hT Ghat V‖ ≤
      ‖Ghat‖ + Real.exp T * (T ^ (1 - α) / (1 - α)) * (Lcst lam gam m (Cw n α * r) * r) := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
  have hr : 0 ≤ r := (norm_nonneg _).trans hV
  have hL : 0 ≤ Lcst lam gam m (Cw n α * r) * r :=
    mul_nonneg (Lcst_nonneg lam gam m (by have := Cw_nonneg (n := n) α; positivity)) hr
  have hfac : 0 ≤ Real.exp T * (T ^ (1 - α) / (1 - α)) := by
    have : 0 < 1 - α := by linarith
    positivity
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [PhiMap_apply]
  refine (norm_add_le _ _).trans (add_le_add (norm_Eop_le t.2.1 _) ?_)
  refine (norm_duhamelL2_le hα0 hα1 t.2.1 (norm_kfun_le hα hm hT hV)).trans ?_
  have := duhamel_factor_mono hα1 t.2.1 t.2.2
  calc Real.exp t * (Lcst lam gam m (Cw n α * r) * r) * ((t : ℝ) ^ (1 - α) / (1 - α))
      = Real.exp t * ((t : ℝ) ^ (1 - α) / (1 - α)) * (Lcst lam gam m (Cw n α * r) * r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this hL

lemma norm_PhiMap_sub_le (hα : (n : ℝ) / 4 < α) (hα1 : α < 1) (hm : 1 ≤ m) (hT : 0 ≤ T)
    (Ghat : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {r : ℝ}
    {V₁ V₂ : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (h₁ : ‖V₁‖ ≤ r) (h₂ : ‖V₂‖ ≤ r) :
    ‖PhiMap (lam := lam) (gam := gam) hα hα1 hm hT Ghat V₁ -
        PhiMap (lam := lam) (gam := gam) hα hα1 hm hT Ghat V₂‖ ≤
      Real.exp T * (T ^ (1 - α) / (1 - α)) * Lcst lam gam m (Cw n α * r) * ‖V₁ - V₂‖ := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
  have hr : 0 ≤ r := (norm_nonneg _).trans h₁
  have hL : 0 ≤ Lcst lam gam m (Cw n α * r) :=
    Lcst_nonneg lam gam m (by have := Cw_nonneg (n := n) α; positivity)
  have hfac : 0 ≤ Real.exp T * (T ^ (1 - α) / (1 - α)) := by
    have : 0 < 1 - α := by linarith
    positivity
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [ContinuousMap.sub_apply, PhiMap_apply, PhiMap_apply, add_sub_add_left_eq_sub,
    duhamelL2_sub hα0 hα1 t.2.1 (continuous_kfun hα hm hT V₁) (continuous_kfun hα hm hT V₂)
      (norm_kfun_le hα hm hT h₁) (norm_kfun_le hα hm hT h₂)]
  refine (norm_duhamelL2_le hα0 hα1 t.2.1 (norm_kfun_sub_le hα hm hT h₁ h₂)).trans ?_
  have := duhamel_factor_mono hα1 t.2.1 t.2.2
  calc Real.exp t * (Lcst lam gam m (Cw n α * r) * ‖V₁ - V₂‖) * ((t : ℝ) ^ (1 - α) / (1 - α))
      = Real.exp t * ((t : ℝ) ^ (1 - α) / (1 - α)) * (Lcst lam gam m (Cw n α * r) * ‖V₁ - V₂‖) := by
        ring
    _ ≤ Real.exp T * (T ^ (1 - α) / (1 - α)) * (Lcst lam gam m (Cw n α * r) * ‖V₁ - V₂‖) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

/-- choice of the existence time -/
lemma exists_small_T {α : ℝ} (hα1 : α < 1) {L : ℝ} (hL : 0 ≤ L) :
    ∃ T : ℝ, 0 < T ∧ Real.exp T * (T ^ (1 - α) / (1 - α)) * L ≤ 1 / 2 := by
  have h1 : 0 < 1 - α := by linarith
  set x : ℝ := (1 - α) / (2 * Real.exp 1 * (L + 1))
  have hx : 0 < x := by positivity
  set T : ℝ := min 1 (x ^ (1 / (1 - α)))
  have hT0 : 0 < T := lt_min one_pos (Real.rpow_pos_of_pos hx _)
  refine ⟨T, hT0, ?_⟩
  have hTe : Real.exp T ≤ Real.exp 1 := Real.exp_le_exp.2 (min_le_left _ _)
  have hTx : T ^ (1 - α) ≤ x := by
    calc T ^ (1 - α) ≤ (x ^ (1 / (1 - α))) ^ (1 - α) :=
          Real.rpow_le_rpow hT0.le (min_le_right _ _) h1.le
      _ = x := by
          rw [← Real.rpow_mul hx.le, one_div_mul_cancel h1.ne', Real.rpow_one]
  have hTa : 0 ≤ T ^ (1 - α) := Real.rpow_nonneg hT0.le _
  calc Real.exp T * (T ^ (1 - α) / (1 - α)) * L
      ≤ Real.exp 1 * (x / (1 - α)) * L := by gcongr
    _ = L / (2 * (L + 1)) := by
        simp only [x]
        field_simp
    _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- **the contraction argument**: a fixed point of `Φ` in the ball of radius `2R` -/
theorem exists_fixedPoint_PhiMap (hα : (n : ℝ) / 4 < α) (hα1 : α < 1) (hm : 1 ≤ m) {R : ℝ}
    (hR : 0 < R) :
    ∃ T : ℝ, ∃ hT : 0 < T, ∀ Ghat : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖Ghat‖ ≤ R → ∃ V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        ‖V‖ ≤ 2 * R ∧ PhiMap (lam := lam) (gam := gam) hα hα1 hm hT.le Ghat V = V := by
  set ρ := 2 * R
  have hρ : 0 ≤ ρ := by positivity
  set L := Lcst lam gam m (Cw n α * ρ)
  have hL : 0 ≤ L := Lcst_nonneg lam gam m (by have := Cw_nonneg (n := n) α; positivity)
  obtain ⟨T, hT, hTsmall⟩ := exists_small_T hα1 hL
  refine ⟨T, hT, fun Ghat hG => ?_⟩
  set Φ := PhiMap (lam := lam) (gam := gam) hα hα1 hm hT.le Ghat
  set B : Set C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    Metric.closedBall 0 ρ
  have hmaps : MapsTo Φ B B := by
    intro V hV
    rw [Metric.mem_closedBall, dist_zero_right] at hV ⊢
    refine (norm_PhiMap_le hα hα1 hm hT.le Ghat hV).trans ?_
    have : Real.exp T * (T ^ (1 - α) / (1 - α)) * (L * ρ) ≤ ρ / 2 := by
      have := mul_le_mul_of_nonneg_right hTsmall hρ
      linarith
    simp only [ρ, L] at this ⊢
    linarith
  have hcontr : ∀ V₁ ∈ B, ∀ V₂ ∈ B, dist (Φ V₁) (Φ V₂) ≤ (1 / 2 : ℝ) * dist V₁ V₂ := by
    intro V₁ h₁ V₂ h₂
    rw [Metric.mem_closedBall, dist_zero_right] at h₁ h₂
    rw [dist_eq_norm, dist_eq_norm]
    refine (norm_PhiMap_sub_le hα hα1 hm hT.le Ghat h₁ h₂).trans ?_
    exact mul_le_mul_of_nonneg_right hTsmall (norm_nonneg _)
  have : CompleteSpace B := (Metric.isClosed_closedBall).completeSpace_coe
  have : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self hρ⟩⟩
  set f : B → B := hmaps.restrict Φ B B
  have hf : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq]
    show dist (Φ x.1) (Φ y.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.1 y.1
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    exact hcontr x.1 x.2 y.1 y.2
  set V := ContractingWith.fixedPoint f hf
  refine ⟨V.1, ?_, ?_⟩
  · have := V.2
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  · have := ContractingWith.fixedPoint_isFixedPt (f := f) hf
    exact congrArg Subtype.val this

end PhiSection

end HunterPDE.Semilinear

end

/-! ## Part: Mild -/
section

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform ContDiff Topology NNReal

namespace HunterPDE.Semilinear

variable {n : ℕ}

open Classical in
/-- the data `g` as an element of `L²` -/
noncomputable def GL2 (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if h : MemLp (fun x => (g x : ℂ)) 2 volume then h.toLp _ else 0

open Classical in
/-- the data on the Fourier side, `ĝ_α = w^α 𝓕g` -/
noncomputable def Ghat (α : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if h : MemLp (wF n (2 * α) (GL2 g)) 2 volume then h.toLp _ else 0

lemma GL2_eq {g : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemLp (fun x => (g x : ℂ)) 2 volume) :
    GL2 g = h.toLp _ := by
  rw [GL2, dif_pos h]

lemma coeFn_GL2 {g : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemLp (fun x => (g x : ℂ)) 2 volume) :
    (GL2 g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun x => (g x : ℂ) := by
  rw [GL2_eq h]; exact h.coeFn_toLp

lemma memLp_wF_GL2 {α : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : hsNormReal n (2 * α) g < ⊤) : MemLp (wF n (2 * α) (GL2 g)) 2 volume := by
  have h := memLp_of_hsNormReal_lt_top hg
  refine ⟨aestronglyMeasurable_wF n _ _, ?_⟩
  rw [GL2_eq h, ← hsNorm_eq_eLpNorm n _ _ h]
  exact hg

lemma norm_Ghat {α : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : hsNormReal n (2 * α) g < ⊤) :
    ‖Ghat α g‖ = (hsNormReal n (2 * α) g).toReal := by
  have h := memLp_of_hsNormReal_lt_top hg
  rw [Ghat, dif_pos (memLp_wF_GL2 hg), Lp.norm_toLp, hsNormReal, hsNorm_eq_eLpNorm n _ _ h,
    GL2_eq h]

lemma mulL2_wpow_Ghat {α : ℝ} (hα : 0 ≤ α) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : hsNormReal n (2 * α) g < ⊤) :
    mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1 (norm_wpow_le_one (by linarith)) (Ghat α g) =
      FT n (GL2 g) := by
  apply Lp.ext
  have hw := memLp_wF_GL2 (α := α) hg
  filter_upwards [coeFn_mulL2 (wpow n (-α)) (continuous_wpow (-α)) 1
    (norm_wpow_le_one (by linarith)) (Ghat α g), (by rw [Ghat, dif_pos hw]; exact hw.coeFn_toLp :
      (Ghat α g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] wF n (2 * α) (GL2 g))] with ξ h1 h2
  rw [h1, h2]
  simp only [wF]
  rw [← mul_assoc]
  have : ((wt n ξ ^ (2 * α / 2) : ℝ) : ℂ) = wpow n α ξ := by
    unfold wpow; congr 2; ring
  rw [this, wpow_mul_wpow, neg_add_cancel, wpow_zero, one_mul]

lemma gaussM_zero (ξ : EuclideanSpace ℝ (Fin n)) : gaussM n 0 ξ = 1 := by
  simp [gaussM]

lemma mulL2_gaussM_zero (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    mulL2 (gaussM n 0) (continuous_gaussM 0) 1 (norm_gaussM_le le_rfl) v = v := by
  apply Lp.ext
  filter_upwards [coeFn_mulL2 (gaussM n 0) (continuous_gaussM 0) 1 (norm_gaussM_le le_rfl) v]
    with ξ h
  rw [h, gaussM_zero, one_mul]

/-- the free evolution term on the physical side -/
lemma Pop_Eop_Ghat {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : hsNormReal n (2 * α) g < ⊤) :
    (Pop n α (Eop n t (Ghat α g)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x => (heatSemigroup (𝕜 := ℝ) n t g x : ℂ) := by
  have h := memLp_of_hsNormReal_lt_top hg
  rw [Pop_Eop hα ht, mulL2_wpow_Ghat hα hg]
  rcases ht.lt_or_eq with ht' | ht'
  · refine (heat_FT ht' (GL2 g)).trans (Eventually.of_forall fun x => ?_)
    rw [heatSemigroup_congr_ae ht' (coeFn_GL2 h), heatSemigroup_ofReal]
  · subst ht'
    rw [mulL2_gaussM_zero, LinearIsometryEquiv.symm_apply_apply]
    refine (coeFn_GL2 h).trans (Eventually.of_forall fun x => ?_)
    simp [heatSemigroup]

section Verify

variable {α lam gam : ℝ} {m : ℕ} {T : ℝ}

/-- the candidate solution: real part of the physical function of the fixed point -/
noncomputable def uOf (n : ℕ) (α : ℝ) (hT : 0 ≤ T)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Pop n α (IccExtend hT V t) : EuclideanSpace ℝ (Fin n) → ℂ) x).re

lemma uOf_ae_bound (hα : (n : ℝ) / 4 < α) (hT : 0 ≤ T)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) (s : ℝ) :
    ∀ᵐ x ∂volume, ‖uOf n α hT V s x‖ ≤ Cw n α * ‖V‖ := by
  filter_upwards [ae_bound_Pop hα (IccExtend hT V s)] with x hx
  refine (Complex.abs_re_le_norm _).trans (hx.trans ?_)
  exact mul_le_mul_of_nonneg_left (norm_IccExtend_le hT V s) (Cw_nonneg α)

lemma uOf_sub_ae_bound (hα : (n : ℝ) / 4 < α) (hT : 0 ≤ T)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) (s s0 : ℝ) :
    ∀ᵐ x ∂volume, ‖uOf n α hT V s x - uOf n α hT V s0 x‖ ≤
      Cw n α * ‖IccExtend hT V s - IccExtend hT V s0‖ := by
  filter_upwards [ae_bound_Pop hα (IccExtend hT V s - IccExtend hT V s0),
    Lp.coeFn_sub (Pop n α (IccExtend hT V s)) (Pop n α (IccExtend hT V s0))] with x hx he
  rw [map_sub, he, Pi.sub_apply] at hx
  simp only [uOf, Real.norm_eq_abs]
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hx

lemma aestronglyMeasurable_uOf (hT : 0 ≤ T)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) (s : ℝ) :
    AEStronglyMeasurable (uOf n α hT V s) volume :=
  Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)

lemma tendsto_uOf (hα : (n : ℝ) / 4 < α) (hT : 0 ≤ T)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) (s0 : ℝ)
    (S : Set ℝ) :
    Tendsto (fun s => eLpNorm (uOf n α hT V s - uOf n α hT V s0) ⊤ volume) (𝓝[S] s0) (𝓝 0) := by
  have hc : Tendsto (fun s => Cw n α * ‖IccExtend hT V s - IccExtend hT V s0‖) (𝓝[S] s0)
      (𝓝 (Cw n α * 0)) := by
    apply Tendsto.const_mul
    have h1 := (V.continuous.Icc_extend' (h := hT)).tendsto s0
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  rw [mul_zero] at hc
  have hc' := ENNReal.tendsto_ofReal hc
  rw [ENNReal.ofReal_zero] at hc'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc'
    (fun _ => zero_le) (fun s => ?_)
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (uOf_sub_ae_bound hα hT V s s0)

lemma nemC_Pop_eq (hT : 0 ≤ T)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) (s : ℝ) :
    nemC lam gam m (Pop n α (IccExtend hT V s) : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun y => ((nemytskii lam gam m (uOf n α hT V s) y : ℝ) : ℂ) := rfl

/-- the Duhamel term of the fixed point, on the physical side -/
lemma Pop_duhamel_ae (hα : (n : ℝ) / 4 < α) (hα1 : α < 1) (hm : 1 ≤ m) (hT : 0 ≤ T)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) {t : ℝ}
    (ht : 0 ≤ t) :
    (Pop n α (duhamelL2 α (kfun n α lam gam m hT V) t) : EuclideanSpace ℝ (Fin n) → ℂ)
      =ᵐ[volume] fun x => ((∫ s in (0 : ℝ)..t,
        heatSemigroup (𝕜 := ℝ) n (t - s) (nemytskii lam gam m (uOf n α hT V s)) x : ℝ) : ℂ) := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
  set u := uOf n α hT V
  set k := kfun n α lam gam m hT V
  set M := Cw n α * ‖V‖
  have hM : 0 ≤ M := mul_nonneg (Cw_nonneg α) (norm_nonneg _)
  set L := Lcst lam gam m M
  have hint := intervalIntegrable_duhamel hα0 hα1 ht (continuous_kfun hα hm hT V)
    (norm_kfun_le (lam := lam) (gam := gam) hα hm hT le_rfl)
  unfold duhamelL2
  rw [← (Pop n α).intervalIntegral_comp_comm hint]
  have hGint : IntervalIntegrable (fun s => Pop n α (Sop n α (t - s) (k s))) volume 0 t :=
    ⟨(Pop n α).integrable_comp hint.1, (Pop n α).integrable_comp hint.2⟩
  have hub : ∀ s, ∀ᵐ y ∂volume, ‖u s y‖ ≤ M := fun s => uOf_ae_bound hα hT V s
  have hm' : ∀ s ∈ Icc 0 t, AEStronglyMeasurable (nemytskii lam gam m (u s)) volume :=
    fun s _ => aestronglyMeasurable_nemytskii lam gam m (aestronglyMeasurable_uOf hT V s)
  have hb' : ∀ s ∈ Icc 0 t, ∀ᵐ y ∂volume, ‖nemytskii lam gam m (u s) y‖ ≤ L * M :=
    fun s _ => nemytskii_ae_bound lam gam hm (hub s)
  have hc' : ∀ s0 ∈ Icc 0 t, Tendsto (fun s => eLpNorm (nemytskii lam gam m (u s) -
      nemytskii lam gam m (u s0)) ⊤ volume) (𝓝[Icc 0 t] s0) (𝓝 0) := by
    intro s0 _
    have h1 := ENNReal.Tendsto.const_mul (tendsto_uOf hα hT V s0 (Icc 0 t))
      (Or.inr (ENNReal.ofReal_ne_top (r := L)))
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) (fun s => ?_)
    exact eLpNorm_nemytskii_sub_le lam gam m hM (hub s) (hub s0)
  have hKm := stronglyMeasurable_heat_param (fun s => nemytskii lam gam m (u s)) hm' hb' hc'
  set K : ℝ × EuclideanSpace ℝ (Fin n) → ℂ := fun p => (((Ico 0 t).indicator
    (fun s => heatSemigroup (𝕜 := ℝ) n (t - s) (nemytskii lam gam m (u s)) p.2) p.1 : ℝ) : ℂ)
  have hK : AEStronglyMeasurable K ((volume.restrict (Ioc 0 t)).prod volume) :=
    (Complex.continuous_ofReal.comp_stronglyMeasurable hKm).aestronglyMeasurable
  have hLM : 0 ≤ L * M := mul_nonneg (Lcst_nonneg lam gam m hM) hM
  have hKb : ∀ p, ‖K p‖ ≤ L * M := by
    intro p
    simp only [K, Complex.norm_real]
    by_cases hp : p.1 ∈ Ico 0 t
    · rw [Set.indicator_of_mem hp]
      exact norm_heat_le_of_ae_bound (sub_pos.2 hp.2) (hb' p.1 (Ico_subset_Icc_self hp)) p.2
    · rw [Set.indicator_of_notMem hp, norm_zero]; exact hLM
  have hGK : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
      (Pop n α (Sop n α (t - s) (k s)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        fun x => K (s, x) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [Measure.ae_ne volume t] with s hne hs
    have hst : s < t := lt_of_le_of_ne hs.2 hne
    have hτ : 0 < t - s := sub_pos.2 hst
    have hsIco : s ∈ Ico 0 t := ⟨hs.1.le, hst⟩
    rw [Pop_Sop hα0 hα1.le hτ]
    have hbP : ∀ᵐ x ∂volume, ‖(Pop n α (IccExtend hT V s) : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ≤ M :=
      (ae_bound_Pop hα (IccExtend hT V s)).mono fun x hx =>
        hx.trans (mul_le_mul_of_nonneg_left (norm_IccExtend_le hT V s) (Cw_nonneg α))
    refine (heat_FT hτ _).trans (Eventually.of_forall fun x => ?_)
    rw [heatSemigroup_congr_ae hτ (coeFn_Nop lam gam hm _ hbP), nemC_Pop_eq hT V s,
      heatSemigroup_ofReal]
    simp only [K, Set.indicator_of_mem hsIco]
    rfl
  refine (intervalIntegral_Lp_ae_eq ht _ hGint K hK (L * M) hKb hGK).trans
    (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume t] with s hne hs
  rw [uIoc_of_le ht] at hs
  have hsIco : s ∈ Ico 0 t := ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩
  simp only [K, Set.indicator_of_mem hsIco]

/-- the fixed point is the Fourier-side form of a solution of the Duhamel formula -/
lemma Pop_fixed_ae (hα : (n : ℝ) / 4 < α) (hα1 : α < 1) (hm : 1 ≤ m) (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : hsNormReal n (2 * α) g < ⊤)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))))
    (hV : PhiMap (lam := lam) (gam := gam) hα hα1 hm hT (Ghat α g) V = V) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    (Pop n α (IccExtend hT V t) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x => (duhamelMap n lam gam m g (uOf n α hT V) t x : ℂ) := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
  have hVt : IccExtend hT V t = Eop n t (Ghat α g) + duhamelL2 α (kfun n α lam gam m hT V) t := by
    rw [IccExtend_of_mem _ _ ht]
    conv_lhs => rw [← hV]
    rfl
  rw [hVt, map_add]
  filter_upwards [Lp.coeFn_add (Pop n α (Eop n t (Ghat α g)))
      (Pop n α (duhamelL2 α (kfun n α lam gam m hT V) t)),
    Pop_Eop_Ghat hα0 ht.1 hg, Pop_duhamel_ae (lam := lam) (gam := gam) hα hα1 hm hT V ht.1]
    with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  simp only [duhamelMap]
  push_cast
  rfl

/-- **the fixed point gives a mild solution** -/
theorem isMildSolution_of_fixed (hα : (n : ℝ) / 4 < α) (hα1 : α < 1) (hm : 1 ≤ m)
    (hT : 0 ≤ T) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : hsNormReal n (2 * α) g < ⊤)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))))
    (hV : PhiMap (lam := lam) (gam := gam) hα hα1 hm hT (Ghat α g) V = V) :
    IsMildSolution n α lam gam m g T (uOf n α hT V) := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
  set u := uOf n α hT V
  -- the real function `u t` represents `P V(t)`
  have hrep : ∀ t ∈ Icc 0 T, (fun x => (u t x : ℂ)) =ᵐ[volume]
      (Pop n α (IccExtend hT V t) : EuclideanSpace ℝ (Fin n) → ℂ) := by
    intro t ht
    filter_upwards [Pop_fixed_ae (lam := lam) (gam := gam) hα hα1 hm hT hg V hV ht] with x hx
    simp only [u, uOf, hx, Complex.ofReal_re]
  have hrepsub : ∀ τ ∈ Icc 0 T, ∀ t ∈ Icc 0 T, (fun x => ((u τ - u t) x : ℂ)) =ᵐ[volume]
      (Pop n α (IccExtend hT V τ - IccExtend hT V t) : EuclideanSpace ℝ (Fin n) → ℂ) := by
    intro τ hτ t ht
    filter_upwards [hrep τ hτ, hrep t ht, Lp.coeFn_sub (Pop n α (IccExtend hT V τ))
      (Pop n α (IccExtend hT V t))] with x h1 h2 h3
    rw [map_sub, h3, Pi.sub_apply, Pi.sub_apply, Complex.ofReal_sub, h1, h2]
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · rw [hsNormReal, hsNorm_congr_ae n _ (hrep t ht), hsNorm_Pop hα0]
    exact Lp.eLpNorm_lt_top _
  · have e : ∀ᶠ τ in 𝓝[Icc 0 T] t, hsNormReal n (2 * α) (u τ - u t) =
        ENNReal.ofReal ‖IccExtend hT V τ - IccExtend hT V t‖ := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [hsNormReal, hsNorm_congr_ae n _ (hrepsub τ hτ t ht), hsNorm_Pop hα0, eLpNorm_Lp_eq]
    refine Tendsto.congr' (EventuallyEq.symm e) ?_
    have h1 := (V.continuous.Icc_extend' (h := hT)).tendsto t
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1
    have h2 := ENNReal.tendsto_ofReal (h1.mono_left (nhdsWithin_le_nhds (s := Icc 0 T)))
    rwa [ENNReal.ofReal_zero] at h2
  · filter_upwards [Pop_fixed_ae (lam := lam) (gam := gam) hα hα1 hm hT hg V hV ht] with x hx
    simp only [u, uOf, hx, Complex.ofReal_re]

end Verify

end HunterPDE.Semilinear

end

/-! ## Part: Lipschitz -/
section

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform ContDiff Topology NNReal

namespace HunterPDE.Semilinear

variable {n : ℕ}

lemma GL2_sub {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : MemLp (fun x => (f₁ x : ℂ)) 2 volume) (h₂ : MemLp (fun x => (f₂ x : ℂ)) 2 volume) :
    GL2 (f₁ - f₂) = GL2 f₁ - GL2 f₂ := by
  have h : MemLp (fun x => ((f₁ - f₂) x : ℂ)) 2 volume := by
    have := h₁.sub h₂
    refine this.congr_norm (by
      exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (show AEStronglyMeasurable (f₁ - f₂) volume from
          (Complex.continuous_re.comp_aestronglyMeasurable h₁.1).sub
            (Complex.continuous_re.comp_aestronglyMeasurable h₂.1) |>.congr (by
              exact Eventually.of_forall fun x => by simp))))) (Eventually.of_forall fun x => ?_)
    simp
  rw [GL2_eq h, GL2_eq h₁, GL2_eq h₂, ← MemLp.toLp_sub]
  apply MemLp.toLp_congr
  exact Eventually.of_forall fun x => by simp

lemma coeFn_Ghat {α : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : hsNormReal n (2 * α) f < ⊤) :
    (Ghat α f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] wF n (2 * α) (GL2 f) := by
  have hw := memLp_wF_GL2 (α := α) hf
  rw [Ghat, dif_pos hw]; exact hw.coeFn_toLp

lemma Ghat_sub {α : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : hsNormReal n (2 * α) f₁ < ⊤) (h₂ : hsNormReal n (2 * α) f₂ < ⊤) :
    Ghat α (f₁ - f₂) = Ghat α f₁ - Ghat α f₂ := by
  have h : hsNormReal n (2 * α) (f₁ - f₂) < ⊤ :=
    (hsNormReal_sub_le n _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h₁, h₂⟩)
  apply Lp.ext
  filter_upwards [coeFn_Ghat h, coeFn_Ghat h₁, coeFn_Ghat h₂,
    Lp.coeFn_sub (Ghat α f₁) (Ghat α f₂),
    wF_sub n (2 * α) (GL2 f₁) (GL2 f₂)] with x e e1 e2 e3 e4
  rw [e, e3, Pi.sub_apply, e1, e2, GL2_sub (memLp_of_hsNormReal_lt_top h₁)
    (memLp_of_hsNormReal_lt_top h₂), e4, Pi.sub_apply]

lemma Pop_Ghat {α : ℝ} (hα : 0 ≤ α) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : hsNormReal n (2 * α) f < ⊤) :
    (Pop n α (Ghat α f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun x => (f x : ℂ) := by
  rw [Pop_apply hα, mulL2_wpow_Ghat hα hf, LinearIsometryEquiv.symm_apply_apply]
  exact coeFn_GL2 (memLp_of_hsNormReal_lt_top hf)

/-- the Fourier-side curve of an `H^{2α}`-continuous curve -/
noncomputable def Vcurve {α T : ℝ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : IsContinuousHs n (2 * α) T u) :
    C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) where
  toFun t := Ghat α (u t)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ τ : Icc (0 : ℝ) T, ‖Ghat α (u τ) - Ghat α (u t)‖ =
        (hsNormReal n (2 * α) (u τ - u t)).toReal := by
      intro τ
      rw [← Ghat_sub (hu.1 τ τ.2) (hu.1 t t.2), norm_Ghat]
      exact (hsNormReal_sub_le n _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hu.1 τ τ.2, hu.1 t t.2⟩)
    simp_rw [e]
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu.2 t t.2)
    rw [ENNReal.toReal_zero] at h1
    have h2 : Tendsto (fun τ : Icc (0 : ℝ) T => (τ : ℝ)) (𝓝 t) (𝓝[Icc 0 T] (t : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto t,
        Eventually.of_forall fun τ => τ.2⟩
    exact h1.comp h2

lemma Vcurve_apply {α T : ℝ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : IsContinuousHs n (2 * α) T u) (t : Icc (0 : ℝ) T) :
    Vcurve u hu t = Ghat α (u t) := rfl

lemma uOf_Vcurve_ae {α T : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : IsContinuousHs n (2 * α) T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    uOf n α hT (Vcurve u hu) t =ᵐ[volume] u t := by
  have e : IccExtend hT (Vcurve u hu) t = Ghat α (u t) := by
    rw [IccExtend_of_mem _ _ ht]; rfl
  filter_upwards [Pop_Ghat hα (hu.1 t ht)] with x hx
  simp only [uOf, e, hx, Complex.ofReal_re]

lemma duhamelMap_congr {lam gam : ℝ} {m : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, w₁ s =ᵐ[volume] w₂ s) :
    duhamelMap n lam gam m g w₁ t = duhamelMap n lam gam m g w₂ t := by
  ext x
  simp only [duhamelMap]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume t] with s hne hs
  rw [uIoc_of_le ht] at hs
  have hτ : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hs.2 hne)
  have hae : nemytskii lam gam m (w₁ s) =ᵐ[volume] nemytskii lam gam m (w₂ s) := by
    filter_upwards [h s (Ioc_subset_Icc_self hs)] with y hy
    simp [nemytskii_apply, hy]
  rw [heatSemigroup_congr_ae hτ hae]

/-- the Duhamel map in Fourier variables, for an arbitrary Fourier-side curve -/
lemma Pop_PhiMap_ae {α lam gam : ℝ} {m : ℕ} {T : ℝ} (hα : (n : ℝ) / 4 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) (hT : 0 ≤ T) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : hsNormReal n (2 * α) g < ⊤)
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    (Pop n α (PhiMap (lam := lam) (gam := gam) hα hα1 hm hT (Ghat α g) V ⟨t, ht⟩) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x => (duhamelMap n lam gam m g (uOf n α hT V) t x : ℂ) := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
  rw [PhiMap_apply, map_add]
  filter_upwards [Lp.coeFn_add (Pop n α (Eop n t (Ghat α g)))
      (Pop n α (duhamelL2 α (kfun n α lam gam m hT V) t)),
    Pop_Eop_Ghat hα0 ht.1 hg, Pop_duhamel_ae (lam := lam) (gam := gam) hα hα1 hm hT V ht.1]
    with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  simp only [duhamelMap]
  push_cast
  rfl

/-- the Duhamel map of an `H^{2α}`-continuous curve, in Fourier variables -/
lemma duhamelMap_rep {α lam gam : ℝ} {m : ℕ} {T : ℝ} (hα : (n : ℝ) / 4 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) (hT : 0 ≤ T) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : hsNormReal n (2 * α) g < ⊤) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : IsContinuousHs n (2 * α) T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (fun x => (duhamelMap n lam gam m g u t x : ℂ)) =ᵐ[volume]
      (Pop n α (PhiMap (lam := lam) (gam := gam) hα hα1 hm hT (Ghat α g) (Vcurve u hu) ⟨t, ht⟩) :
        EuclideanSpace ℝ (Fin n) → ℂ) := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
  have e := duhamelMap_congr (lam := lam) (gam := gam) (m := m) g (w₁ := u)
    (w₂ := uOf n α hT (Vcurve u hu)) ht.1
    (fun s hs => (uOf_Vcurve_ae hα0 hT u hu ⟨hs.1, hs.2.trans ht.2⟩).symm)
  rw [e]
  exact (Pop_PhiMap_ae hα hα1 hm hT hg _ ht).symm

lemma norm_Vcurve_apply {α T : ℝ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : IsContinuousHs n (2 * α) T u) (t : Icc (0 : ℝ) T) :
    ‖Vcurve u hu t‖ = (hsNormReal n (2 * α) (u t)).toReal := by
  rw [Vcurve_apply, norm_Ghat (hu.1 t t.2)]

lemma ofReal_norm_le_supHsNorm {α T : ℝ}
    (V : C(Icc (0 : ℝ) T, Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))))
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ∀ t : Icc (0 : ℝ) T, ‖V t‖ = (hsNormReal n (2 * α) (w t)).toReal) :
    ENNReal.ofReal ‖V‖ ≤ supHsNorm n (2 * α) T w := by
  by_cases htop : supHsNorm n (2 * α) T w = ⊤
  · rw [htop]; exact le_top
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  rw [ContinuousMap.norm_le _ ENNReal.toReal_nonneg]
  intro t
  rw [h t]
  apply ENNReal.toReal_mono htop
  exact le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) T) => hsNormReal n (2 * α) (w t)) (t : ℝ) t.2

lemma max_pow_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    max a b ^ k ≤ a ^ k + b ^ k := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; have := pow_nonneg ha k; linarith
  · rw [max_eq_left h]; have := pow_nonneg hb k; linarith

/-- **Lemma 5.51**: `Φ` maps `C([0,T];H^{2α})` to itself and is locally Lipschitz. -/
theorem duhamel_lipschitz' (n : ℕ) (α : ℝ) (hα : (n : ℝ) / 4 < α) (hα1 : α < 1)
    (lam gam : ℝ) (m : ℕ) (hm : 1 ≤ m) (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ∃ C : ℝ, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, hsNormReal n (2 * α) g < ⊤ →
      ∀ T : ℝ, 0 < T → T ≤ T₀ →
        (∀ u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ, IsContinuousHs n (2 * α) T u →
          IsContinuousHs n (2 * α) T (duhamelMap n lam gam m g u)) ∧
        (∀ u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
          IsContinuousHs n (2 * α) T u → IsContinuousHs n (2 * α) T v →
          supHsNorm n (2 * α) T
              (fun t => duhamelMap n lam gam m g u t - duhamelMap n lam gam m g v t) ≤
            ENNReal.ofReal (C * T ^ (1 - α)) *
              (1 + supHsNorm n (2 * α) T u ^ (m - 1) + supHsNorm n (2 * α) T v ^ (m - 1)) *
              supHsNorm n (2 * α) T (fun t => u t - v t)) := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.le
  have h1α : 0 < 1 - α := by linarith
  set c0 := |lam| + |gam| * m * (Cw n α) ^ (m - 1)
  have hc0 : 0 ≤ c0 := by have := Cw_nonneg (n := n) α; positivity
  refine ⟨Real.exp T₀ / (1 - α) * c0, fun g hg T hT hTT₀ => ⟨?_, ?_⟩⟩
  · intro u hu
    set Φ := PhiMap (lam := lam) (gam := gam) hα hα1 hm hT.le (Ghat α g) (Vcurve u hu)
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [hsNormReal, hsNorm_congr_ae n _ (duhamelMap_rep (lam := lam) (gam := gam) hα hα1 hm hT.le hg u hu ht),
        hsNorm_Pop hα0]
      exact Lp.eLpNorm_lt_top _
    · have e : ∀ᶠ τ in 𝓝[Icc 0 T] t, hsNormReal n (2 * α)
          (duhamelMap n lam gam m g u τ - duhamelMap n lam gam m g u t) =
          ENNReal.ofReal ‖IccExtend hT.le Φ τ - IccExtend hT.le Φ t‖ := by
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        rw [IccExtend_of_mem _ _ hτ, IccExtend_of_mem _ _ ht, ← eLpNorm_Lp_eq,
          ← hsNorm_Pop hα0, map_sub, hsNormReal]
        apply hsNorm_congr_ae
        filter_upwards [duhamelMap_rep (lam := lam) (gam := gam) hα hα1 hm hT.le hg u hu hτ,
          duhamelMap_rep (lam := lam) (gam := gam) hα hα1 hm hT.le hg u hu ht,
          Lp.coeFn_sub (Pop n α (Φ ⟨τ, hτ⟩)) (Pop n α (Φ ⟨t, ht⟩))] with x h1 h2 h3
        rw [h3, Pi.sub_apply, Complex.ofReal_sub, h1, h2]
        rfl
      refine Tendsto.congr' (EventuallyEq.symm e) ?_
      have h1 := (Φ.continuous.Icc_extend' (h := hT.le)).tendsto t
      rw [tendsto_iff_norm_sub_tendsto_zero] at h1
      have h2 := ENNReal.tendsto_ofReal (h1.mono_left (nhdsWithin_le_nhds (s := Icc 0 T)))
      rwa [ENNReal.ofReal_zero] at h2
  · intro u v hu hv
    set Vu := Vcurve u hu
    set Vv := Vcurve v hv
    set Φu := PhiMap (lam := lam) (gam := gam) hα hα1 hm hT.le (Ghat α g) Vu
    set Φv := PhiMap (lam := lam) (gam := gam) hα hα1 hm hT.le (Ghat α g) Vv
    set a := ‖Vu‖
    set b := ‖Vv‖
    set d := ‖Vu - Vv‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hd : 0 ≤ d := norm_nonneg _
    set r := max a b
    have hsupU : ENNReal.ofReal a ≤ supHsNorm n (2 * α) T u :=
      ofReal_norm_le_supHsNorm Vu u (norm_Vcurve_apply u hu)
    have hsupV : ENNReal.ofReal b ≤ supHsNorm n (2 * α) T v :=
      ofReal_norm_le_supHsNorm Vv v (norm_Vcurve_apply v hv)
    have hsupUV : ENNReal.ofReal d ≤ supHsNorm n (2 * α) T (fun t => u t - v t) := by
      apply ofReal_norm_le_supHsNorm (Vu - Vv) (fun t => u t - v t)
      intro t
      rw [ContinuousMap.sub_apply, Vcurve_apply, Vcurve_apply,
        ← Ghat_sub (hu.1 t t.2) (hv.1 t t.2), norm_Ghat]
      exact (hsNormReal_sub_le n _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hu.1 t t.2, hv.1 t t.2⟩)
    set B := Real.exp T * (T ^ (1 - α) / (1 - α)) * Lcst lam gam m (Cw n α * r) * d
    have hstep : supHsNorm n (2 * α) T
        (fun t => duhamelMap n lam gam m g u t - duhamelMap n lam gam m g v t) ≤
        ENNReal.ofReal B := by
      apply iSup₂_le
      intro t ht
      have hΦ := norm_PhiMap_sub_le (lam := lam) (gam := gam) hα hα1 hm hT.le (Ghat α g)
        (V₁ := Vu) (V₂ := Vv) (r := r) (le_max_left _ _) (le_max_right _ _)
      have e : hsNormReal n (2 * α)
          (duhamelMap n lam gam m g u t - duhamelMap n lam gam m g v t) =
          ENNReal.ofReal ‖Φu ⟨t, ht⟩ - Φv ⟨t, ht⟩‖ := by
        rw [← eLpNorm_Lp_eq, ← hsNorm_Pop hα0, map_sub, hsNormReal]
        apply hsNorm_congr_ae
        filter_upwards [duhamelMap_rep (lam := lam) (gam := gam) hα hα1 hm hT.le hg u hu ht,
          duhamelMap_rep (lam := lam) (gam := gam) hα hα1 hm hT.le hg v hv ht,
          Lp.coeFn_sub (Pop n α (Φu ⟨t, ht⟩)) (Pop n α (Φv ⟨t, ht⟩))] with x h1 h2 h3
        rw [h3, Pi.sub_apply, Complex.ofReal_sub, h1, h2]
        rfl
      rw [e]
      apply ENNReal.ofReal_le_ofReal
      rw [← ContinuousMap.sub_apply]
      exact ((Φu - Φv).norm_coe_le_norm _).trans hΦ
    refine hstep.trans ?_
    -- comparison of constants
    have hCw := Cw_nonneg (n := n) α
    have hL : Lcst lam gam m (Cw n α * r) ≤ c0 * (1 + a ^ (m - 1) + b ^ (m - 1)) := by
      have hr : r ^ (m - 1) ≤ a ^ (m - 1) + b ^ (m - 1) := max_pow_le_add ha hb _
      have hpa := pow_nonneg ha (m - 1)
      have hpb := pow_nonneg hb (m - 1)
      have hCwp := pow_nonneg hCw (m - 1)
      simp only [Lcst, c0]
      rw [mul_pow]
      have h1 : |gam| * m * (Cw n α ^ (m - 1) * r ^ (m - 1)) ≤
          |gam| * m * Cw n α ^ (m - 1) * (a ^ (m - 1) + b ^ (m - 1)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hr (by positivity)
      have h2 : 0 ≤ |gam| * m * Cw n α ^ (m - 1) := by positivity
      nlinarith [abs_nonneg lam]
    have hB : B ≤ Real.exp T₀ / (1 - α) * c0 * T ^ (1 - α) *
        (1 + a ^ (m - 1) + b ^ (m - 1)) * d := by
      have hT1 : 0 ≤ T ^ (1 - α) := Real.rpow_nonneg hT.le _
      have he : Real.exp T ≤ Real.exp T₀ := Real.exp_le_exp.2 hTT₀
      have hLn : 0 ≤ Lcst lam gam m (Cw n α * r) :=
        Lcst_nonneg lam gam m (mul_nonneg hCw (le_max_of_le_left ha))
      calc B = Real.exp T * (T ^ (1 - α) / (1 - α)) * Lcst lam gam m (Cw n α * r) * d := rfl
        _ ≤ Real.exp T₀ * (T ^ (1 - α) / (1 - α)) * (c0 * (1 + a ^ (m - 1) + b ^ (m - 1))) * d := by
          gcongr
        _ = _ := by field_simp
    calc ENNReal.ofReal B
        ≤ ENNReal.ofReal (Real.exp T₀ / (1 - α) * c0 * T ^ (1 - α) *
            (1 + a ^ (m - 1) + b ^ (m - 1)) * d) := ENNReal.ofReal_le_ofReal hB
      _ = ENNReal.ofReal (Real.exp T₀ / (1 - α) * c0 * T ^ (1 - α)) *
            (1 + ENNReal.ofReal a ^ (m - 1) + ENNReal.ofReal b ^ (m - 1)) * ENNReal.ofReal d := by
          have hx : 0 ≤ Real.exp T₀ / (1 - α) * c0 * T ^ (1 - α) := by
            have := Real.rpow_nonneg hT.le (1 - α)
            have := Real.exp_pos T₀
            positivity
          have hpa : 0 ≤ a ^ (m - 1) := pow_nonneg ha _
          have hpb : 0 ≤ b ^ (m - 1) := pow_nonneg hb _
          have hy : 0 ≤ 1 + a ^ (m - 1) + b ^ (m - 1) := by linarith
          have hy1 : (0 : ℝ) ≤ 1 + a ^ (m - 1) := by linarith
          rw [ENNReal.ofReal_mul (mul_nonneg hx hy), ENNReal.ofReal_mul hx,
            ENNReal.ofReal_add hy1 hpb, ENNReal.ofReal_add zero_le_one hpa, ENNReal.ofReal_one,
            ENNReal.ofReal_pow ha, ENNReal.ofReal_pow hb]
      _ ≤ _ := by gcongr

end HunterPDE.Semilinear

end

open MeasureTheory
open scoped ENNReal
open HunterPDE.Semilinear

theorem solution (n : ℕ) (α : ℝ) (hα : (n : ℝ) / 4 < α) (hα1 : α < 1)
    (lam gam : ℝ) (m : ℕ) (hm : 1 ≤ m) (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ∃ C : ℝ, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, hsNormReal n (2 * α) g < ⊤ →
      ∀ T : ℝ, 0 < T → T ≤ T₀ →
        (∀ u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ, IsContinuousHs n (2 * α) T u →
          IsContinuousHs n (2 * α) T (duhamelMap n lam gam m g u)) ∧
        (∀ u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
          IsContinuousHs n (2 * α) T u → IsContinuousHs n (2 * α) T v →
          supHsNorm n (2 * α) T
              (fun t => duhamelMap n lam gam m g u t - duhamelMap n lam gam m g v t) ≤
            ENNReal.ofReal (C * T ^ (1 - α)) *
              (1 + supHsNorm n (2 * α) T u ^ (m - 1) + supHsNorm n (2 * α) T v ^ (m - 1)) *
              supHsNorm n (2 * α) T (fun t => u t - v t)) :=
  duhamel_lipschitz' n α hα hα1 lam gam m hm T₀ hT₀
