-- Prove2me | solution 1 for MatrixSenseRank.Testing.Supplement.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:55:53.474663+00:00
-- url     : https://prove2.me/submissions/94269b6b-741c-464a-8c99-198e3ebc8fb4

import Mathlib
import Definitions.hex_97.hex_76.Def_MatrixSenseRank_Testing_Supplement_Priors
import Definitions.hex_ba.hex_46.Def_MatrixSenseRank_Testing_Supplement_Divergences

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixSenseRank.Testing.Supplement.Dev.LB

instance matSecondCountable (n m : ℕ) : SecondCountableTopology (Mat n m) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin m → ℝ))

instance matMetrizable (n m : ℕ) : TopologicalSpace.PseudoMetrizableSpace (Mat n m) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin m → ℝ))

/-- Standard Gaussian vector law. -/
noncomputable abbrev gam (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

lemma coordinateLaw_eq (n : ℕ) : coordinateLaw (gaussianReal 0 1) n = gam n := rfl

lemma measurable_entry {n m : ℕ} (i : Fin n) (j : Fin m) :
    Measurable (fun X : Mat n m => X i j) :=
  (continuous_id.matrix_elem i j).measurable

lemma measurable_matOf {n m : ℕ} :
    Measurable (fun f : Fin n → Fin m → ℝ => (Matrix.of f : Mat n m)) := by
  have hc : Continuous (Matrix.of : (Fin n → Fin m → ℝ) → Mat n m) := continuous_id
  exact hc.measurable

instance fullGaussian_prob (n m : ℕ) : IsProbabilityMeasure (fullGaussian n m) := by
  unfold fullGaussian coordinateLaw
  exact Measure.isProbabilityMeasure_map measurable_matOf.aemeasurable

lemma measurable_frob {n m : ℕ} {α : Type*} [MeasurableSpace α] {f g : α → Mat n m}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => frobeniusInner (f a) (g a)) := by
  unfold frobeniusInner
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_entry i j).comp hf).mul ((measurable_entry i j).comp hg)

/-! ### Gaussian tilting -/

lemma lintegral_gaussian_tilt (t : ℝ) (ht : 0 < 1 + 2 * t) (v : ℝ≥0) (hv : (v : ℝ) = (1 + 2 * t)⁻¹)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x * ENNReal.ofReal (Real.exp (-t * x ^ 2)) ∂gaussianReal 0 1
      = ENNReal.ofReal (Real.sqrt (1 + 2 * t))⁻¹ * ∫⁻ x, f x ∂gaussianReal 0 v := by
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hv
    exact (inv_ne_zero ht.ne') hv.symm
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero 0 hv0,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  have key : gaussianPDFReal 0 1 x * Real.exp (-t * x ^ 2)
      = (Real.sqrt (1 + 2 * t))⁻¹ * gaussianPDFReal 0 v x := by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, hv]
    have h1 : Real.sqrt (2 * Real.pi * (1 + 2 * t)⁻¹)
        = Real.sqrt (2 * Real.pi) * (Real.sqrt (1 + 2 * t))⁻¹ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv]
    have h2 : Real.sqrt (1 + 2 * t) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    rw [h1, mul_assoc, ← Real.exp_add]
    have h3 : -x ^ 2 / 2 + -t * x ^ 2 = -x ^ 2 / (2 * (1 + 2 * t)⁻¹) := by
      field_simp
      ring
    rw [h3, mul_inv, inv_inv]
    field_simp
  calc ENNReal.ofReal (gaussianPDFReal 0 1 x) * (f x * ENNReal.ofReal (Real.exp (-t * x ^ 2)))
      = f x * ENNReal.ofReal (gaussianPDFReal 0 1 x * Real.exp (-t * x ^ 2)) := by
        rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]; ring
    _ = _ := by
        rw [key, ENNReal.ofReal_mul (by positivity)]; ring

lemma lintegral_exp_sq (t : ℝ) (ht : 0 < 1 + 2 * t) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-t * x ^ 2)) ∂gaussianReal 0 1
      = ENNReal.ofReal (Real.sqrt (1 + 2 * t))⁻¹ := by
  have h := lintegral_gaussian_tilt t ht (1 + 2 * t)⁻¹.toNNReal
    (Real.coe_toNNReal _ (inv_pos.mpr ht).le) (fun _ => 1) measurable_const
  simp only [one_mul, lintegral_one, measure_univ, mul_one] at h
  exact h

lemma lintegral_sq_exp_sq (t : ℝ) (ht : 0 < 1 + 2 * t) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) * ENNReal.ofReal (Real.exp (-t * x ^ 2)) ∂gaussianReal 0 1
      = ENNReal.ofReal ((Real.sqrt (1 + 2 * t))⁻¹ * (1 + 2 * t)⁻¹) := by
  set v : ℝ≥0 := ⟨(1 + 2 * t)⁻¹, (inv_pos.mpr ht).le⟩ with hv
  rw [lintegral_gaussian_tilt t ht v rfl _ (by fun_prop),
    ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
    simpa using this
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg x)]
  congr 1
  have h1 := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h1
  exact h1

/-! ### Sphere integral -/

lemma lintegral_polar_gauss (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F (x ^ 2 + y ^ 2) ∂gaussianReal 0 1 ∂gaussianReal 0 1
      = ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) * F (r ^ 2) := by
  set G : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) * F (p.1 ^ 2 + p.2 ^ 2)
    with hG
  have hGm : Measurable G := by
    refine Measurable.mul (by fun_prop) (hF.comp (by fun_prop))
  have h1 : ∫⁻ x, ∫⁻ y, F (x ^ 2 + y ^ 2) ∂gaussianReal 0 1 ∂gaussianReal 0 1
      = ∫⁻ p : ℝ × ℝ, G p := by
    have hm : ∀ x : ℝ, Measurable (fun y => F (x ^ 2 + y ^ 2)) :=
      fun x => hF.comp (by fun_prop)
    rw [Measure.volume_eq_prod, lintegral_prod _ hGm.aemeasurable]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)]
    swap
    · have hm2 : Measurable (fun p : ℝ × ℝ => F (p.1 ^ 2 + p.2 ^ 2)) := hF.comp (by fun_prop)
      exact hm2.lintegral_prod_right'
    refine lintegral_congr fun x => ?_
    rw [Pi.mul_apply, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (hm x),
      ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul (hm x))]
    refine lintegral_congr fun y => ?_
    simp only [hG, Pi.mul_apply, gaussianPDF]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 2
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    have h2 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have h3 : -(x ^ 2 + y ^ 2) / 2 = -x ^ 2 / 2 + -y ^ 2 / 2 := by ring
    rw [h3, Real.exp_add]
    conv_rhs => rw [← h2, mul_inv]
    ring
  rw [h1, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have hsq : ∀ p : ℝ × ℝ, G (polarCoord.symm p)
      = ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-p.1 ^ 2 / 2)) * F (p.1 ^ 2) := by
    intro p
    have : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq p.2
      linear_combination (p.1 ^ 2) * this
    simp only [hG, polarCoord_symm_apply, this]
  simp only [hsq, smul_eq_mul]
  have hm3 : Measurable (fun r : ℝ => ENNReal.ofReal r *
      (ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-r ^ 2 / 2)) * F (r ^ 2))) := by
    refine Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) (hF.comp (by fun_prop)))
  refine (lintegral_prod _ (by exact (hm3.comp measurable_fst).aemeasurable)).trans ?_
  refine lintegral_congr fun r => ?_
  dsimp only
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  have h4 : ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2))
      = ENNReal.ofReal r * ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-r ^ 2 / 2))
        * ENNReal.ofReal (Real.pi - -Real.pi) ∨ r < 0 := by
    rcases lt_or_ge r 0 with h | h
    · exact Or.inr h
    · left
      rw [← ENNReal.ofReal_mul h, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
  rcases h4 with h4 | h4
  · rw [h4]; ring
  · have h5 : ENNReal.ofReal r = 0 := ENNReal.ofReal_of_nonpos h4.le
    have h6 : ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) = 0 :=
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h4.le (Real.exp_pos _).le)
    rw [h5, h6]; simp

lemma lintegral_polar_scaled (F : ℝ → ℝ≥0∞) (hF : Measurable F) (s : ℝ) (hs : 0 < s) :
    ∫⁻ x, ∫⁻ y, F (x ^ 2 + y ^ 2) ∂gaussianReal 0 1 ∂gaussianReal 0 1
      = ∫⁻ ρ in Set.Ioi (0:ℝ), ENNReal.ofReal (s / 2 * Real.exp (-(s * ρ) / 2)) * F (s * ρ) := by
  rw [lintegral_polar_gauss F hF]
  set φ : ℝ → ℝ := fun ρ => Real.sqrt (s * ρ) with hφ
  have himg : φ '' Set.Ioi 0 = Set.Ioi 0 := by
    ext r
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact Real.sqrt_pos.mpr (mul_pos hs hρ)
    · intro hr
      have hr' : (0:ℝ) < r := hr
      refine ⟨r ^ 2 / s, div_pos (pow_pos hr' 2) hs, ?_⟩
      simp only [hφ]
      rw [mul_div_cancel₀ _ hs.ne', Real.sqrt_sq hr'.le]
  have hder : ∀ ρ ∈ Set.Ioi (0:ℝ),
      HasDerivWithinAt φ (s / (2 * Real.sqrt (s * ρ))) (Set.Ioi 0) ρ := by
    intro ρ hρ
    have h1 : HasDerivAt (fun ρ => s * ρ) s ρ := by
      simpa using (hasDerivAt_id ρ).const_mul s
    exact (h1.sqrt (mul_pos hs hρ).ne').hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi 0) := by
    intro a ha b hb hab
    have := congrArg (fun z => z ^ 2) hab
    simp only [hφ] at this
    rw [Real.sq_sqrt (mul_pos hs ha).le, Real.sq_sqrt (mul_pos hs hb).le] at this
    exact mul_left_cancel₀ hs.ne' this
  conv_lhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hsρ : 0 < s * ρ := mul_pos hs hρ
  have h2 : Real.sqrt (s * ρ) ^ 2 = s * ρ := Real.sq_sqrt hsρ.le
  have h3 : 0 < Real.sqrt (s * ρ) := Real.sqrt_pos.mpr hsρ
  simp only [hφ, h2]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (div_pos hs (by positivity))]
  congr 2
  field_simp

lemma lintegral_pi_prod {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : ι) → α i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  have hi : iIndepFun (fun i (x : ∀ i, α i) => f i (x i)) (Measure.pi μ) :=
    iIndepFun_pi (X := f) (fun i => (hf i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    (fun i => (hf i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval μ i).lintegral_comp (hf i)

lemma lintegral_sumsq_exp (m : ℕ) (ρ : ℝ) (hρ : 0 < 1 + ρ) :
    ∫⁻ b, ENNReal.ofReal ((∑ i, b i ^ 2) * Real.exp (-(ρ / 2) * ∑ i, b i ^ 2)) ∂gam m
      = ENNReal.ofReal (m * ((Real.sqrt (1 + ρ))⁻¹ ^ m * (1 + ρ)⁻¹)) := by
  have ht : 0 < 1 + 2 * (ρ / 2) := by linarith
  have h2t : 1 + 2 * (ρ / 2) = 1 + ρ := by ring
  set e : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(ρ/2) * x ^ 2)) with he
  set q : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ 2) * e x with hq
  have hem : Measurable e := by fun_prop
  have hqm : Measurable q := by fun_prop
  have hexp : ∀ b : Fin m → ℝ,
      ENNReal.ofReal ((∑ i, b i ^ 2) * Real.exp (-(ρ / 2) * ∑ i, b i ^ 2))
        = ∑ i, ∏ j, (if j = i then q else e) (b j) := by
    intro b
    have hE : ENNReal.ofReal (Real.exp (-(ρ / 2) * ∑ i, b i ^ 2)) = ∏ j, e (b j) := by
      rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
      exact fun i _ => (Real.exp_pos _).le
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => sq_nonneg _), hE,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => (if j = i then q else e) (b j))
        (Finset.mem_univ i)]
    simp only [if_true, hq]
    rw [mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  have hmi : ∀ i j : Fin m, Measurable (if j = i then q else e) := by
    intro i j; split <;> assumption
  have hsm : ∫⁻ b, ∑ i, ∏ j, (if j = i then q else e) (b j) ∂gam m
      = ∑ i, ∫⁻ b, ∏ j, (if j = i then q else e) (b j) ∂gam m :=
    lintegral_finsetSum (μ := gam m) Finset.univ
      (f := fun i (b : Fin m → ℝ) => ∏ j, (if j = i then q else e) (b j))
      (fun i _ => Finset.measurable_prod _ fun j _ => (hmi i j).comp (measurable_pi_apply j))
  rw [lintegral_congr hexp, hsm]
  have hI : ∀ i : Fin m, ∫⁻ b, ∏ j, (if j = i then q else e) (b j) ∂gam m
      = ENNReal.ofReal ((Real.sqrt (1 + ρ))⁻¹ ^ m * (1 + ρ)⁻¹) := by
    intro i
    rw [gam, lintegral_pi_prod _ _ (hmi i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [if_true]
    have hr : ∏ j ∈ Finset.univ.erase i, ∫⁻ y, (if j = i then q else e) y ∂gaussianReal 0 1
        = ENNReal.ofReal (Real.sqrt (1 + ρ))⁻¹ ^ (m - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (Real.sqrt (1 + ρ))⁻¹),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      intro j hj
      rw [if_neg (Finset.ne_of_mem_erase hj)]
      simp only [he]
      rw [lintegral_exp_sq _ ht, h2t]
    rw [hr]
    simp only [hq, he]
    rw [lintegral_sq_exp_sq _ ht, h2t, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hm : m - 1 + 1 = m := by have := i.pos; omega
    have hsplit : (Real.sqrt (1 + ρ))⁻¹ ^ m
        = (Real.sqrt (1 + ρ))⁻¹ ^ (m - 1) * (Real.sqrt (1 + ρ))⁻¹ := by rw [← pow_succ, hm]
    rw [hsplit]
    ring
  rw [Finset.sum_congr rfl fun i _ => hI i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

lemma lintegral_one_add_rpow (a : ℝ) (ha : a < -1) :
    ∫⁻ ρ in Set.Ioi (0:ℝ), ENNReal.ofReal ((1 + ρ) ^ a) = ENNReal.ofReal (-1 / (a + 1)) := by
  have hmp : MeasurePreserving (fun x : ℝ => 1 + x) volume volume :=
    measurePreserving_add_left volume 1
  have hemb : MeasurableEmbedding (fun x : ℝ => 1 + x) :=
    (MeasurableEquiv.addLeft (1:ℝ)).measurableEmbedding
  have h1 := hmp.setLIntegral_comp_preimage_emb hemb (fun u => ENNReal.ofReal (u ^ a)) (Set.Ioi 1)
  have h2 : (fun x : ℝ => 1 + x) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by
    ext x; simp
  rw [h2] at h1
  rw [h1]
  have hint : IntegrableOn (fun u : ℝ => u ^ a) (Set.Ioi 1) := integrableOn_Ioi_rpow_of_lt ha one_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_Ioi_rpow_of_lt ha one_pos, Real.one_rpow]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    exact Real.rpow_nonneg (le_of_lt (lt_trans one_pos hu)) _

lemma ae_sumsq_pos (m : ℕ) (hm : 0 < m) : ∀ᵐ b ∂gam m, 0 < ∑ i, b i ^ 2 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h := Measure.pi_hyperplane (fun _ : Fin m => gaussianReal 0 1) ⟨0, hm⟩ 0
  have h' : ∀ᵐ b ∂gam m, b ⟨0, hm⟩ ≠ 0 := by
    rw [ae_iff]
    simpa [gam] using h
  filter_upwards [h'] with b hb
  refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨⟨0, hm⟩, Finset.mem_univ _, ?_⟩
  positivity

/-- `E (1 + (x²+y²)/S)^T = m/(m-2T)` for `S` chi-square with `m` degrees of freedom. -/
lemma ratio_integral (m T : ℕ) (h : 2 * T < m) :
    ∫⁻ b, ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((1 + (x ^ 2 + y ^ 2) / ∑ i, b i ^ 2) ^ T)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 ∂gam m
      = ENNReal.ofReal (m / (m - 2 * T)) := by
  have hm : 0 < m := by omega
  have hSm : Measurable (fun b : Fin m → ℝ => ∑ i, b i ^ 2) := by fun_prop
  have step : ∀ᵐ b ∂gam m,
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((1 + (x ^ 2 + y ^ 2) / ∑ i, b i ^ 2) ^ T)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1)
      = ∫⁻ ρ in Set.Ioi (0:ℝ), ENNReal.ofReal ((1 + ρ) ^ T / 2) *
          ENNReal.ofReal ((∑ i, b i ^ 2) * Real.exp (-(ρ / 2) * ∑ i, b i ^ 2)) := by
    filter_upwards [ae_sumsq_pos m hm] with b hb
    set s := ∑ i, b i ^ 2 with hs
    rw [lintegral_polar_scaled (fun q => ENNReal.ofReal ((1 + q / s) ^ T)) (by fun_prop) s hb]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hρ0 : (0:ℝ) < ρ := hρ
    have h1 : s * ρ / s = ρ := mul_div_cancel_left₀ _ hb.ne'
    simp only [h1]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2 : -(s * ρ) / 2 = -(ρ / 2) * s := by ring
    rw [h2]; ring
  rw [lintegral_congr_ae step]
  have hjm : Measurable (Function.uncurry fun (b : Fin m → ℝ) (ρ : ℝ) =>
      ENNReal.ofReal ((1 + ρ) ^ T / 2) *
        ENNReal.ofReal ((∑ i, b i ^ 2) * Real.exp (-(ρ / 2) * ∑ i, b i ^ 2))) := by
    unfold Function.uncurry; fun_prop
  rw [lintegral_lintegral_swap hjm.aemeasurable]
  have hmT : (0:ℝ) < (m:ℝ) - 2 * T := by
    have : ((2 * T : ℕ) : ℝ) < (m:ℝ) := by exact_mod_cast h
    push_cast at this; linarith
  set a : ℝ := (T:ℝ) - m / 2 - 1 with ha
  have ha1 : a < -1 := by rw [ha]; linarith
  have inner : ∀ ρ ∈ Set.Ioi (0:ℝ),
      (∫⁻ b, ENNReal.ofReal ((1 + ρ) ^ T / 2) *
        ENNReal.ofReal ((∑ i, b i ^ 2) * Real.exp (-(ρ / 2) * ∑ i, b i ^ 2)) ∂gam m)
      = ENNReal.ofReal (m / 2) * ENNReal.ofReal ((1 + ρ) ^ a) := by
    intro ρ hρ
    have hρ0 : (0:ℝ) < ρ := hρ
    have h1 : (0:ℝ) < 1 + ρ := by linarith
    rw [lintegral_const_mul _ (by fun_prop), lintegral_sumsq_exp m ρ h1,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : (Real.sqrt (1 + ρ))⁻¹ ^ m = (1 + ρ) ^ (-((m:ℝ) / 2)) := by
      rw [Real.rpow_neg h1.le, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul h1.le]
      congr 2; ring
    have e2 : (1 + ρ) ^ a = (1 + ρ) ^ T * (1 + ρ) ^ (-((m:ℝ) / 2)) * (1 + ρ)⁻¹ := by
      rw [← Real.rpow_natCast (1 + ρ) T, ← Real.rpow_neg_one (1 + ρ), ← Real.rpow_add h1,
        ← Real.rpow_add h1]
      congr 1
    rw [e1, e2]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi inner,
    lintegral_const_mul _ (by fun_prop), lintegral_one_add_rpow a ha1,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h3 : a + 1 = -(((m:ℝ) - 2 * T) / 2) := by rw [ha]; ring
  rw [h3]
  field_simp

def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

/-- The integrand in coordinates. -/
noncomputable def coordF (m T : ℕ) (g : Fin (m + 2) → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - g 0 ^ 2 / (∑ i, g i ^ 2) - g 1 ^ 2 / (∑ i, g i ^ 2)))⁻¹ ^ T

lemma measurable_coordF (m T : ℕ) : Measurable (coordF m T) := by
  unfold coordF; fun_prop

lemma lintegral_pi_two (m : ℕ) (F : (Fin (m + 2) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ g, F g ∂gam (m + 2)
      = ∫⁻ b, ∫⁻ x, ∫⁻ y, F (Fin.cons x (Fin.cons y b))
          ∂gaussianReal 0 1 ∂gaussianReal 0 1 ∂gam m := by
  have step : ∀ (k : ℕ) (G : (Fin (k + 1) → ℝ) → ℝ≥0∞), Measurable G →
      ∫⁻ g, G g ∂gam (k + 1)
        = ∫⁻ p : ℝ × (Fin k → ℝ), G (Fin.cons p.1 p.2) ∂(gaussianReal 0 1).prod (gam k) := by
    intro k G hG
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => gaussianReal 0 1) 0).symm
    rw [gam, ← h.lintegral_comp hG]
    refine lintegral_congr fun p => ?_
    congr 1
    show (Fin.insertNth (α := fun _ => ℝ) 0 p.1 p.2 : Fin (k+1) → ℝ)
      = Fin.cons (α := fun _ => ℝ) p.1 p.2
    rw [Fin.insertNth_zero']
  have hcons : ∀ k : ℕ, Measurable (fun p : ℝ × (Fin k → ℝ) => (Fin.cons (α := fun _ => ℝ) p.1 p.2 : Fin (k+1) → ℝ)) := by
    intro k
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using measurable_fst
    · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
  have hF1 : Measurable (fun p : ℝ × (Fin (m+1) → ℝ) => F (Fin.cons p.1 p.2)) :=
    hF.comp (hcons (m+1))
  rw [step (m+1) F hF, lintegral_prod_symm _ hF1.aemeasurable]
  have hG : Measurable (fun v : Fin (m+1) → ℝ => ∫⁻ x, F (Fin.cons x v) ∂gaussianReal 0 1) :=
    hF1.lintegral_prod_left'
  have hcm : Measurable (fun q : (ℝ × (Fin m → ℝ)) × ℝ =>
      F (Fin.cons q.2 (Fin.cons q.1.1 q.1.2))) := by
    refine hF1.comp (measurable_snd.prodMk ((hcons m).comp measurable_fst))
  rw [step m _ hG, lintegral_prod_symm]
  swap
  · exact (hG.comp (hcons m)).aemeasurable
  refine lintegral_congr fun b => ?_
  have hb : Measurable (fun p : ℝ × ℝ => F (Fin.cons p.1 (Fin.cons p.2 b))) :=
    hcm.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  exact lintegral_lintegral_swap (f := fun y x => F (Fin.cons x (Fin.cons y b)))
    (hcm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable

lemma coord_integral (m T : ℕ) (h : 2 * T < m) :
    ∫⁻ g, coordF m T g ∂gam (m + 2) = ENNReal.ofReal (m / (m - 2 * T)) := by
  have hm : 0 < m := by omega
  rw [lintegral_pi_two m _ (measurable_coordF m T), ← ratio_integral m T h]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_sumsq_pos m hm] with b hb
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  unfold coordF
  have hsum : ∑ i, (Fin.cons x (Fin.cons y b) : Fin (m+2) → ℝ) i ^ 2
      = x ^ 2 + y ^ 2 + ∑ i, b i ^ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  have h1 : (1 : Fin (m+2)) = Fin.succ 0 := rfl
  rw [hsum, h1]
  simp only [Fin.cons_zero, Fin.cons_succ]
  set s := ∑ i, b i ^ 2
  have hN : 0 < x ^ 2 + y ^ 2 + s := by positivity
  have h2 : 1 - x ^ 2 / (x ^ 2 + y ^ 2 + s) - y ^ 2 / (x ^ 2 + y ^ 2 + s)
      = s / (x ^ 2 + y ^ 2 + s) := by
    field_simp
    ring
  have h3 : 0 < s / (x ^ 2 + y ^ 2 + s) := div_pos hb hN
  rw [h2, ← ENNReal.ofReal_inv_of_pos h3, ← ENNReal.ofReal_pow (inv_nonneg.mpr h3.le), inv_div]
  congr 2
  field_simp
  ring

/-! ### Rotations -/

noncomputable abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma gam_rotate {n : ℕ} (O : E n ≃ₗᵢ[ℝ] E n) (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ g, F (WithLp.ofLp (O (WithLp.toLp 2 g))) ∂gam n = ∫⁻ g, F g ∂gam n := by
  have h1 : (gam n).map (WithLp.toLp 2) = stdGaussian (E n) := map_pi_eq_stdGaussian
  have h2 : ∀ G : E n → ℝ≥0∞, Measurable G →
      ∫⁻ g, G (WithLp.toLp 2 g) ∂gam n = ∫⁻ x, G x ∂stdGaussian (E n) := by
    intro G hG
    rw [← h1, lintegral_map hG (by fun_prop)]
  have hFo : Measurable (fun x : E n => F (WithLp.ofLp x)) := hF.comp (by fun_prop)
  have hO : Measurable O := O.continuous.measurable
  rw [h2 (fun x => F (WithLp.ofLp (O x))) (hFo.comp hO), ← lintegral_map hFo hO,
    stdGaussian_map O, ← h2 _ hFo]

noncomputable def sphF {n : ℕ} (T : ℕ) (u1 u2 v : Fin n → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - dot u1 v ^ 2 - dot u2 v ^ 2))⁻¹ ^ T

lemma dot_unitDirection_sq {n : ℕ} (u h : Fin n → ℝ) :
    dot u (unitDirection h) ^ 2 = dot u h ^ 2 / ∑ i, h i ^ 2 := by
  have h1 : dot u (unitDirection h) = dot u h / vectorNorm h := by
    unfold dot unitDirection
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, div_pow]
  unfold vectorNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

lemma sphere_integral (m T : ℕ) (h : 2 * T < m) (u1 u2 : Fin (m + 2) → ℝ)
    (h1 : dot u1 u1 = 1) (h2 : dot u2 u2 = 1) (h12 : dot u1 u2 = 0) :
    ∫⁻ g, sphF T u1 u2 (unitDirection g) ∂gam (m + 2) = ENNReal.ofReal (m / (m - 2 * T)) := by
  set v : Fin (m+2) → E (m+2) := Fin.cons (WithLp.toLp 2 u1) (Fin.cons (WithLp.toLp 2 u2) 0) with hv
  have hinner : ∀ a b : Fin (m+2) → ℝ,
      inner ℝ (WithLp.toLp 2 a : E (m+2)) (WithLp.toLp 2 b) = dot a b := by
    intro a b
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have v0 : v 0 = WithLp.toLp 2 u1 := rfl
  have v1 : v 1 = WithLp.toLp 2 u2 := rfl
  have hs : ∀ i : Fin (m+2), i ∈ ({0, 1} : Set (Fin (m+2))) → i = 0 ∨ i = 1 := by
    intro i hi; simpa using hi
  have hon : Orthonormal ℝ (({0, 1} : Set (Fin (m+2))).restrict v) := by
    rw [orthonormal_iff_ite]
    have h21 : dot u2 u1 = 0 := by
      rw [← h12]; unfold dot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h01 : (0 : Fin (m+2)) ≠ 1 := by
      intro hc; exact absurd (congrArg Fin.val hc) (by simp)
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Subtype.mk.injEq]
    show inner ℝ (v i) (v j) = if i = j then (1:ℝ) else 0
    rcases hs i hi with rfl | rfl <;> rcases hs j hj with rfl | rfl
    · rw [if_pos rfl, v0, hinner, h1]
    · rw [if_neg h01, v0, v1, hinner, h12]
    · rw [if_neg h01.symm, v0, v1, hinner, h21]
    · rw [if_pos rfl, v1, hinner, h2]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := E (m+2)) (ι := Fin (m+2)) (by simp) hon
  have hb0 : b 0 = WithLp.toLp 2 u1 := by rw [hb 0 (by simp), v0]
  have hb1 : b 1 = WithLp.toLp 2 u2 := by rw [hb 1 (by simp), v1]
  rw [← coord_integral m T h, ← gam_rotate b.repr (coordF m T) (measurable_coordF m T)]
  refine lintegral_congr fun g => ?_
  have c0 : WithLp.ofLp (b.repr (WithLp.toLp 2 g)) 0 = dot u1 g := by
    rw [b.repr_apply_apply, hb0, hinner]
  have c1 : WithLp.ofLp (b.repr (WithLp.toLp 2 g)) 1 = dot u2 g := by
    rw [b.repr_apply_apply, hb1, hinner]
  have cn : ∑ i, WithLp.ofLp (b.repr (WithLp.toLp 2 g)) i ^ 2 = ∑ i, g i ^ 2 := by
    have := congrArg (fun r => r ^ 2) (b.repr.norm_map (WithLp.toLp 2 g))
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at this
    exact this
  unfold sphF coordF
  rw [c0, c1, cn, dot_unitDirection_sq, dot_unitDirection_sq]

/-! ### Almost sure facts about Gram–Schmidt -/

variable {n : ℕ}

lemma dot_self_unit (g : Fin n → ℝ) (hg : g ≠ 0) :
    dot (unitDirection g) (unitDirection g) = 1 := by
  have hpos : 0 < ∑ i, g i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
    have : g i ≠ 0 := by simpa using hi
    positivity
  have h2 : vectorNorm g ^ 2 = ∑ i, g i ^ 2 := by
    unfold vectorNorm; rw [Real.sq_sqrt hpos.le]
  have h3 : dot (unitDirection g) (unitDirection g) = (∑ i, g i ^ 2) / vectorNorm g ^ 2 := by
    unfold dot unitDirection
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, h2, div_self hpos.ne']

noncomputable def resid (g h : Fin n → ℝ) : Fin n → ℝ :=
  fun i => h i - (∑ j, unitDirection g j * h j) * unitDirection g i

lemma secondDirection_eq (g h : Fin n → ℝ) : secondDirection g h = unitDirection (resid g h) := rfl

lemma dot_unit_second (g h : Fin n → ℝ) (hg : g ≠ 0) :
    dot (unitDirection g) (secondDirection g h) = 0 := by
  have h0 : dot (unitDirection g) (resid g h) = 0 := by
    have h1 := dot_self_unit g hg
    unfold dot at h1 ⊢
    unfold resid
    simp only [mul_sub, Finset.sum_sub_distrib]
    have : ∑ i, unitDirection g i * ((∑ j, unitDirection g j * h j) * unitDirection g i)
        = (∑ j, unitDirection g j * h j) * ∑ i, unitDirection g i * unitDirection g i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h1, mul_one, sub_self]
  rw [secondDirection_eq]
  unfold dot at h0 ⊢
  have : ∑ i, unitDirection g i * unitDirection (resid g h) i
      = (∑ i, unitDirection g i * resid g h i) / vectorNorm (resid g h) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      show unitDirection g i * (resid g h i / vectorNorm (resid g h)) = _
      ring
  rw [this, h0, zero_div]

lemma ae_ne_zero (hn : 1 ≤ n) : ∀ᵐ g ∂gam n, g ≠ 0 := by
  filter_upwards [ae_sumsq_pos n hn] with g hg
  rintro rfl
  simp at hg

lemma gam_ac (n : ℕ) : gam n ≪ (volume : Measure (Fin n → ℝ)) := by
  unfold gam
  induction n with
  | zero => rw [volume_pi, Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
      have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).symm
      have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
      rw [← h1.map_eq, ← h2.map_eq]
      refine Measure.AbsolutelyContinuous.map ?_ (MeasurableEquiv.measurable _)
      exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih

lemma ae_resid_ne_zero (hn : 2 ≤ n) (g : Fin n → ℝ) : ∀ᵐ h ∂gam n, resid g h ≠ 0 := by
  rw [ae_iff]
  refine gam_ac n ?_
  have hsub : {a : Fin n → ℝ | ¬resid g a ≠ 0} ⊆ (Submodule.span ℝ {unitDirection g} : Set _) := by
    intro h hh
    simp only [ne_eq, not_not, Set.mem_setOf_eq] at hh
    refine Submodule.mem_span_singleton.mpr ⟨∑ j, unitDirection g j * h j, ?_⟩
    funext i
    have := congrFun hh i
    simp only [resid, Pi.zero_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  refine measure_mono_null hsub (Measure.addHaar_submodule volume _ ?_)
  intro htop
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({unitDirection g} : Set (Fin n → ℝ))) ≤ 1 := by
    have := finrank_span_le_card (R := ℝ) ({unitDirection g} : Set (Fin n → ℝ))
    simpa using this
  rw [htop, finrank_top, Module.finrank_fin_fun] at h1
  omega

/-- Almost surely the Gram–Schmidt pair is orthonormal. -/
lemma ae_orthonormal (hn : 2 ≤ n) :
    ∀ᵐ g ∂gam n, ∀ᵐ h ∂gam n,
      dot (unitDirection g) (unitDirection g) = 1 ∧
      dot (secondDirection g h) (secondDirection g h) = 1 ∧
      dot (unitDirection g) (secondDirection g h) = 0 := by
  filter_upwards [ae_ne_zero (n := n) (by omega)] with g hg
  filter_upwards [ae_resid_ne_zero hn g] with h hh
  exact ⟨dot_self_unit g hg, dot_self_unit _ hh, dot_unit_second g h hg⟩

lemma measurable_unitDirection : Measurable (unitDirection (n := n)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold unitDirection vectorNorm; fun_prop

lemma measurable_secondDirection :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => secondDirection p.1 p.2) := by
  refine measurable_unitDirection.comp (measurable_pi_iff.mpr fun i => ?_)
  have hu1 : ∀ j, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => unitDirection p.1 j) :=
    fun j => (measurable_pi_apply j).comp (measurable_unitDirection.comp measurable_fst)
  have h2 : ∀ j, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 j) :=
    fun j => (measurable_pi_apply j).comp measurable_snd
  exact (h2 i).sub ((Finset.measurable_sum _ fun j _ => (hu1 j).mul (h2 j)).mul (hu1 i))

/-! ### One-sample second moment of the likelihood ratio -/

lemma lintegral_exp_fullGaussian_linear (C D : Mat n n) (h : frobeniusInner C D = 0) :
    Measure.map (fun X => (frobeniusInner C X, frobeniusInner D X)) (fullGaussian n n)
      = (gaussianReal 0 (frobeniusInner C C).toNNReal).prod
          (gaussianReal 0 (frobeniusInner D D).toNNReal) := by
  have hmeas : Measurable (fun X : Mat n n => (frobeniusInner C X, frobeniusInner D X)) :=
    (measurable_frob measurable_const measurable_id).prodMk
      (measurable_frob measurable_const measurable_id)
  have : IsProbabilityMeasure (Measure.map (fun X => (frobeniusInner C X, frobeniusInner D X))
      (fullGaussian n n)) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hnn : ∀ A : Mat n n, 0 ≤ frobeniusInner A A := fun A =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  refine Measure.ext_of_charFunDual ?_
  funext L
  rw [charFunDual_prod]
  set s : ℝ := L (1, 0) with hs
  set t : ℝ := L (0, 1) with ht
  have hL : ∀ a b : ℝ, L (a, b) = a * s + b * t := by
    intro a b
    have : (a, b) = a • ((1:ℝ), (0:ℝ)) + b • ((0:ℝ), (1:ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul]
    rfl
  have h1 : ∀ w : ℝ≥0, charFunDual (gaussianReal 0 w) (L.comp (.inl ℝ ℝ ℝ))
      = Complex.exp (-(w * s ^ 2) / 2) := by
    intro w
    rw [charFunDual_apply]
    have : ∀ x : ℝ, (L.comp (.inl ℝ ℝ ℝ)) x = s * x := by
      intro x
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hL]; ring
    simp only [this]
    have h2 := charFun_gaussianReal (μ := 0) (v := w) s
    rw [charFun_apply_real] at h2
    simp only [Complex.ofReal_mul]
    rw [h2]
    congr 1; push_cast; ring
  have h2 : ∀ w : ℝ≥0, charFunDual (gaussianReal 0 w) (L.comp (.inr ℝ ℝ ℝ))
      = Complex.exp (-(w * t ^ 2) / 2) := by
    intro w
    rw [charFunDual_apply]
    have : ∀ x : ℝ, (L.comp (.inr ℝ ℝ ℝ)) x = t * x := by
      intro x
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hL]; ring
    simp only [this]
    have h2 := charFun_gaussianReal (μ := 0) (v := w) t
    rw [charFun_apply_real] at h2
    simp only [Complex.ofReal_mul]
    rw [h2]
    congr 1; push_cast; ring
  rw [h1, h2, charFunDual_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  unfold fullGaussian coordinateLaw
  rw [integral_map measurable_matOf.aemeasurable]
  swap
  · exact (Measurable.comp (g := fun p : ℝ × ℝ => Complex.exp ((L p : ℂ) * Complex.I))
      (by fun_prop) hmeas).aestronglyMeasurable
  have hprod : ∀ f : Fin n → Fin n → ℝ,
      Complex.exp ((L (frobeniusInner C (Matrix.of f), frobeniusInner D (Matrix.of f)) : ℂ)
        * Complex.I)
      = ∏ i, ∏ j, Complex.exp (((s * C i j + t * D i j : ℝ) : ℂ) * (f i j : ℂ) * Complex.I) := by
    intro f
    simp only [← Complex.exp_sum]
    congr 1
    rw [hL]
    unfold frobeniusInner
    simp only [Matrix.of_apply]
    push_cast
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [hprod]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (f := fun i (x : Fin n → ℝ) => ∏ j, Complex.exp (((s * C i j + t * D i j : ℝ) : ℂ) * (x j : ℂ)
      * Complex.I))]
  have hone : ∀ c : ℝ, ∫ x : ℝ, Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1
      = Complex.exp (-((c:ℂ) ^ 2) / 2) := by
    intro c
    have h2 := charFun_gaussianReal (μ := 0) (v := 1) c
    rw [charFun_apply_real] at h2
    rw [h2]
    congr 1; push_cast; ring
  have hrow : ∀ i : Fin n, ∫ x : Fin n → ℝ, ∏ j, Complex.exp (((s * C i j + t * D i j : ℝ) : ℂ)
        * (x j : ℂ) * Complex.I) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      = ∏ j, Complex.exp (-(((s * C i j + t * D i j : ℝ) : ℂ) ^ 2) / 2) := by
    intro i
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin n => gaussianReal 0 1)
      (f := fun j (y : ℝ) => Complex.exp (((s * C i j + t * D i j : ℝ) : ℂ) * (y : ℂ) * Complex.I))]
    exact Finset.prod_congr rfl fun j _ => hone _
  rw [Finset.prod_congr rfl fun i _ => hrow i]
  simp only [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [Real.coe_toNNReal _ (hnn C), Real.coe_toNNReal _ (hnn D)]
  have key : ∑ i, ∑ j, (s * C i j + t * D i j) ^ 2
      = frobeniusInner C C * s ^ 2 + frobeniusInner D D * t ^ 2 := by
    have : ∑ i, ∑ j, (s * C i j + t * D i j) ^ 2
        = frobeniusInner C C * s ^ 2 + frobeniusInner D D * t ^ 2
          + 2 * s * t * frobeniusInner C D := by
      unfold frobeniusInner
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, h]; ring
  have key' := congrArg (fun r : ℝ => (r : ℂ)) key
  push_cast at key' ⊢
  simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [key']
  ring

lemma lintegral_exp_sq_gaussian (c : ℝ) (v : ℝ≥0) (h : 0 < 1 - 2 * c * v) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * x ^ 2)) ∂gaussianReal 0 v
      = ENNReal.ofReal (Real.sqrt (1 - 2 * c * v))⁻¹ := by
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => Real.sqrt v * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt]
  rw [hmap, lintegral_map (by fun_prop) (by fun_prop)]
  have ht : 0 < 1 + 2 * (-(c * v)) := by linarith
  have := lintegral_exp_sq (-(c * v)) ht
  have e : ∀ x : ℝ, c * (Real.sqrt v * x) ^ 2 = -(-(c * (v:ℝ))) * x ^ 2 := by
    intro x; rw [mul_pow, Real.sq_sqrt v.coe_nonneg]; ring
  simp only [e]
  rw [this]
  congr 3; ring

attribute [local irreducible] fullGaussian frobeniusInner gaussianPDFReal gaussianReal

/-- The one-sample likelihood ratio. -/
noncomputable def lr (η : ℝ) (A : Mat n n) (x : Observation n n) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianPDFReal (frobeniusInner A x.1) (η ^ 2).toNNReal x.2 /
    gaussianPDFReal 0 (1 + η ^ 2).toNNReal x.2)

lemma measurable_lr (η : ℝ) :
    Measurable (fun p : Mat n n × Observation n n => lr η p.1 p.2) := by
  have h1 : Measurable (fun p : Mat n n × Observation n n => frobeniusInner p.1 p.2.1) :=
    measurable_frob measurable_fst (measurable_fst.comp measurable_snd)
  have h2 : Measurable (fun p : Mat n n × Observation n n => p.2.2) :=
    measurable_snd.comp measurable_snd
  unfold lr gaussianPDFReal
  fun_prop

noncomputable def nullOne (n : ℕ) (η : ℝ) : Measure (Observation n n) :=
  (fullGaussian n n).prod (gaussianReal 0 (1 + η ^ 2).toNNReal)

noncomputable def altOne (η : ℝ) (A : Mat n n) : Measure (Observation n n) :=
  Measure.map (fun p : Mat n n × ℝ => (p.1, frobeniusInner A p.1 + η * p.2))
    ((fullGaussian n n).prod (gaussianReal 0 1))

instance nullOne_prob (η : ℝ) : IsProbabilityMeasure (nullOne n η) := by
  unfold nullOne; infer_instance

lemma measurable_altOne_map (η : ℝ) (A : Mat n n) :
    Measurable (fun p : Mat n n × ℝ => (p.1, frobeniusInner A p.1 + η * p.2)) :=
  measurable_fst.prodMk ((measurable_frob measurable_const measurable_fst).add
    (measurable_snd.const_mul η))

instance altOne_prob (η : ℝ) (A : Mat n n) : IsProbabilityMeasure (altOne η A) :=
  Measure.isProbabilityMeasure_map (measurable_altOne_map η A).aemeasurable

lemma altOne_eq (η : ℝ) (hη : η ≠ 0) (A : Mat n n) :
    altOne η A = (nullOne n η).withDensity (lr η A) := by
  have hv : (η ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hw : (1 + η ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hlr : Measurable (lr η A) := (measurable_lr η).comp (measurable_const.prodMk measurable_id)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hlr hf, altOne, nullOne,
    lintegral_map hf (measurable_altOne_map η A),
    lintegral_prod (fun p => f (p.1, frobeniusInner A p.1 + η * p.2))
      (hf.comp (measurable_altOne_map η A)).aemeasurable,
    lintegral_prod _ (hlr.mul hf).aemeasurable]
  refine lintegral_congr fun X => ?_
  set a := frobeniusInner A X with ha
  have hfX : Measurable (fun y => f (X, y)) := hf.comp (measurable_const.prodMk measurable_id)
  have hmap : gaussianReal a (η ^ 2).toNNReal
      = (gaussianReal 0 1).map (fun g => a + η * g) := by
    have h1 : (gaussianReal 0 1).map (fun g => a + η * g)
        = ((gaussianReal 0 1).map (fun g => η * g)).map (fun z => a + z) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [h1, gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg η)]
  have hl : ∫⁻ y, f (X, a + η * y) ∂gaussianReal 0 1
      = ∫⁻ y, f (X, y) ∂gaussianReal a (η ^ 2).toNNReal := by
    rw [hmap, lintegral_map hfX (by fun_prop)]
  have hlrX : Measurable (fun y => lr η A (X, y)) :=
    hlr.comp (measurable_const.prodMk measurable_id)
  rw [hl, gaussianReal_of_var_ne_zero a hv, gaussianReal_of_var_ne_zero 0 hw,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hfX,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (show Measurable (fun y => (lr η A * f) (X, y)) from hlrX.mul hfX)]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply, gaussianPDF, lr]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_div_cancel₀]
  exact (gaussianPDFReal_pos _ _ _ hw).ne'

/-- The `y`-integral of the product of two likelihood ratios. -/
lemma y_integral (v : ℝ) (hv : 0 < v) (a b : ℝ) :
    ∫⁻ y, ENNReal.ofReal (gaussianPDFReal a v.toNNReal y / gaussianPDFReal 0 (1 + v).toNNReal y *
        (gaussianPDFReal b v.toNNReal y / gaussianPDFReal 0 (1 + v).toNNReal y))
        ∂gaussianReal 0 (1 + v).toNNReal
      = ENNReal.ofReal ((1 + v) / (Real.sqrt v * Real.sqrt (2 + v)) *
          Real.exp ((a + b) ^ 2 / (4 * (2 + v))) * Real.exp (-(a - b) ^ 2 / (4 * v))) := by
  have hv' : v.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv
  have hw : (1 + v).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have c1 : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv.le
  have c2 : ((1 + v).toNNReal : ℝ) = 1 + v := Real.coe_toNNReal _ (by positivity)
  rw [gaussianReal_of_var_ne_zero 0 hw,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (by unfold gaussianPDFReal; fun_prop)]
  set s2 := 1 + v with hs2
  set lam : ℝ := (2 + v) / (v * s2) with hlam
  have hs0 : 0 < s2 := by positivity
  have hlam0 : 0 < lam := by positivity
  set μ0 : ℝ := (a + b) / (v * lam) with hμ0
  set K : ℝ := Real.sqrt s2 / (Real.sqrt (2 * Real.pi) * v) *
    Real.exp ((a + b) ^ 2 / (2 * v ^ 2 * lam) - (a ^ 2 + b ^ 2) / (2 * v)) with hK
  have hpt : ∀ y : ℝ, gaussianPDFReal 0 s2.toNNReal y *
      (gaussianPDFReal a v.toNNReal y / gaussianPDFReal 0 s2.toNNReal y *
        (gaussianPDFReal b v.toNNReal y / gaussianPDFReal 0 s2.toNNReal y))
      = K * Real.exp (-(lam / 2) * (y - μ0) ^ 2) := by
    intro y
    have h0 : gaussianPDFReal 0 s2.toNNReal y ≠ 0 := (gaussianPDFReal_pos _ _ _ hw).ne'
    have h1 : gaussianPDFReal 0 s2.toNNReal y *
        (gaussianPDFReal a v.toNNReal y / gaussianPDFReal 0 s2.toNNReal y *
          (gaussianPDFReal b v.toNNReal y / gaussianPDFReal 0 s2.toNNReal y))
        = gaussianPDFReal a v.toNNReal y * gaussianPDFReal b v.toNNReal y
            / gaussianPDFReal 0 s2.toNNReal y := by
      field_simp
    rw [h1]
    simp only [gaussianPDFReal, c1, c2, sub_zero]
    have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
      Real.sqrt_mul (by positivity) _
    have e2 : Real.sqrt (2 * Real.pi * s2) = Real.sqrt (2 * Real.pi) * Real.sqrt s2 :=
      Real.sqrt_mul (by positivity) _
    have e3 : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
    have e4 : Real.exp (-(y - a) ^ 2 / (2 * v)) * Real.exp (-(y - b) ^ 2 / (2 * v))
        / Real.exp (-y ^ 2 / (2 * s2))
        = Real.exp ((a + b) ^ 2 / (2 * v ^ 2 * lam) - (a ^ 2 + b ^ 2) / (2 * v))
          * Real.exp (-(lam / 2) * (y - μ0) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
      congr 1
      have h2v : (0:ℝ) < 2 + v := by positivity
      rw [hμ0, hlam, hs2]
      field_simp
      ring
    have h5 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h6 : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have h7 : Real.sqrt s2 ≠ 0 := (Real.sqrt_pos.mpr hs0).ne'
    rw [e1, e2, hK, mul_assoc (Real.sqrt s2 / _), ← e4]
    have h8 : Real.exp (-y ^ 2 / (2 * s2)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    rw [sq (Real.sqrt v), e3]
  have hrw : ∀ y : ℝ, (gaussianPDF 0 s2.toNNReal * fun y => ENNReal.ofReal
      (gaussianPDFReal a v.toNNReal y / gaussianPDFReal 0 s2.toNNReal y *
        (gaussianPDFReal b v.toNNReal y / gaussianPDFReal 0 s2.toNNReal y))) y
      = ENNReal.ofReal (K * Real.exp (-(lam / 2) * (y - μ0) ^ 2)) := by
    intro y
    simp only [Pi.mul_apply, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), hpt]
  simp only [hrw]
  have hint : Integrable (fun y => K * Real.exp (-(lam / 2) * (y - μ0) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (half_pos hlam0)).comp_sub_right μ0).const_mul K
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by
    have : 0 ≤ K := by rw [hK]; positivity
    positivity)]
  congr 1
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => Real.exp (-(lam / 2) * y ^ 2)) μ0,
    integral_gaussian]
  have e5 : Real.sqrt (Real.pi / (lam / 2))
      = Real.sqrt (2 * Real.pi) * Real.sqrt v * Real.sqrt s2 / Real.sqrt (2 + v) := by
    have : Real.pi / (lam / 2) = 2 * Real.pi * v * s2 / (2 + v) := by
      rw [hlam]; field_simp
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
  have e6 : Real.exp ((a + b) ^ 2 / (2 * v ^ 2 * lam) - (a ^ 2 + b ^ 2) / (2 * v))
      = Real.exp ((a + b) ^ 2 / (4 * (2 + v))) * Real.exp (-(a - b) ^ 2 / (4 * v)) := by
    rw [← Real.exp_add]
    congr 1
    have h2v : (0:ℝ) < 2 + v := by positivity
    rw [hlam, hs2]
    field_simp
    ring
  have e7 : Real.sqrt s2 * Real.sqrt s2 = s2 := Real.mul_self_sqrt hs0.le
  have e8 : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
  have h5 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h6 : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have h9 : Real.sqrt (2 + v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hK, e5, e6]
  field_simp
  rw [sq (Real.sqrt v), sq (Real.sqrt s2), e7, e8]
  ring

lemma one_sample (η : ℝ) (hη : η ≠ 0) (A B : Mat n n)
    (hA : frobeniusInner A A = 1) (hB : frobeniusInner B B = 1)
    (h0 : 0 ≤ frobeniusInner A B) (h1 : frobeniusInner A B ≤ 1) :
    ∫⁻ x, lr η A x * lr η B x ∂nullOne n η
      = ENNReal.ofReal ((1 + η ^ 2) / (1 + η ^ 2 - frobeniusInner A B)) := by
  set v := η ^ 2 with hv
  have hv0 : 0 < v := by positivity
  set c := frobeniusInner A B with hc
  have hlrA : Measurable (lr η A) := (measurable_lr η).comp (measurable_const.prodMk measurable_id)
  have hlrB : Measurable (lr η B) := (measurable_lr η).comp (measurable_const.prodMk measurable_id)
  rw [nullOne, lintegral_prod (fun x => lr η A x * lr η B x) (hlrA.mul hlrB).aemeasurable]
  have hinner : ∀ X : Mat n n,
      ∫⁻ y, lr η A (X, y) * lr η B (X, y) ∂gaussianReal 0 (1 + η ^ 2).toNNReal
      = ENNReal.ofReal ((1 + v) / (Real.sqrt v * Real.sqrt (2 + v))) *
        (ENNReal.ofReal (Real.exp ((4 * (2 + v))⁻¹ * (frobeniusInner (A + B) X) ^ 2)) *
         ENNReal.ofReal (Real.exp (-(4 * v)⁻¹ * (frobeniusInner (A - B) X) ^ 2))) := by
    intro X
    have e1 : frobeniusInner (A + B) X = frobeniusInner A X + frobeniusInner B X := by
      unfold frobeniusInner
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    have e2 : frobeniusInner (A - B) X = frobeniusInner A X - frobeniusInner B X := by
      unfold frobeniusInner
      simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have : ∀ y, lr η A (X, y) * lr η B (X, y) = ENNReal.ofReal
        (gaussianPDFReal (frobeniusInner A X) v.toNNReal y / gaussianPDFReal 0 (1 + v).toNNReal y *
          (gaussianPDFReal (frobeniusInner B X) v.toNNReal y /
            gaussianPDFReal 0 (1 + v).toNNReal y)) := by
      intro y
      unfold lr
      rw [← ENNReal.ofReal_mul (div_nonneg (gaussianPDFReal_nonneg _ _ _)
        (gaussianPDFReal_nonneg _ _ _))]
    simp only [this]
    rw [← hv, y_integral v hv0, e1, e2, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), mul_assoc]
    congr 4
    · ring
    · ring
  simp only [hinner]
  have hm1 : Measurable (fun X : Mat n n => frobeniusInner (A + B) X) :=
    measurable_frob measurable_const measurable_id
  have hm2 : Measurable (fun X : Mat n n => frobeniusInner (A - B) X) :=
    measurable_frob measurable_const measurable_id
  rw [lintegral_const_mul _ (by fun_prop)]
  have hBA : frobeniusInner B A = c := by
    rw [hc]; unfold frobeniusInner
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have expand : ∀ s t : ℝ, frobeniusInner (A + s • B) (A + t • B)
      = frobeniusInner A A + t * frobeniusInner A B + s * frobeniusInner B A
        + s * t * frobeniusInner B B := by
    intro s t
    unfold frobeniusInner
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hP : A + B = A + (1:ℝ) • B := by rw [one_smul]
  have hM : A - B = A + (-1:ℝ) • B := by rw [neg_one_smul, sub_eq_add_neg]
  have hPM : frobeniusInner (A + B) (A - B) = 0 := by
    rw [hP, hM, expand, hA, hB, hBA, ← hc]; ring
  have hPP : frobeniusInner (A + B) (A + B) = 2 + 2 * c := by
    rw [hP, expand, hA, hB, hBA, ← hc]; ring
  have hMM : frobeniusInner (A - B) (A - B) = 2 - 2 * c := by
    rw [hM, expand, hA, hB, hBA, ← hc]; ring
  have hlaw := lintegral_exp_fullGaussian_linear (A + B) (A - B) hPM
  rw [hPP, hMM] at hlaw
  set F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp ((4 * (2 + v))⁻¹ * z ^ 2)) with hF
  set G : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-(4 * v)⁻¹ * z ^ 2)) with hG
  have hFm : Measurable F := by fun_prop
  have hGm : Measurable G := by fun_prop
  have hsplit : ∫⁻ X, F (frobeniusInner (A + B) X) * G (frobeniusInner (A - B) X) ∂fullGaussian n n
      = (∫⁻ z, F z ∂gaussianReal 0 (2 + 2 * c).toNNReal) *
        ∫⁻ z, G z ∂gaussianReal 0 (2 - 2 * c).toNNReal := by
    rw [← lintegral_prod_mul hFm.aemeasurable hGm.aemeasurable, ← hlaw, lintegral_map]
    · exact (hFm.comp measurable_fst).mul (hGm.comp measurable_snd)
    · exact hm1.prodMk hm2
  change ENNReal.ofReal _ * ∫⁻ X, F (frobeniusInner (A + B) X) * G (frobeniusInner (A - B) X)
    ∂fullGaussian n n = _
  rw [hsplit]
  have c1 : ((2 + 2 * c).toNNReal : ℝ) = 2 + 2 * c := Real.coe_toNNReal _ (by linarith)
  have c2 : ((2 - 2 * c).toNNReal : ℝ) = 2 - 2 * c := Real.coe_toNNReal _ (by linarith)
  have h2v : (0:ℝ) < 2 + v := by positivity
  have hd : 0 < 1 + v - c := by linarith
  have q1 : 1 - 2 * (4 * (2 + v))⁻¹ * (2 + 2 * c) = (1 + v - c) / (2 + v) := by
    field_simp; ring
  have q2 : 1 - 2 * (-(4 * v)⁻¹) * (2 - 2 * c) = (1 + v - c) / v := by
    field_simp; ring
  simp only [hF, hG]
  rw [lintegral_exp_sq_gaussian, lintegral_exp_sq_gaussian]
  · rw [c1, c2, q1, q2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.sqrt_div hd.le, Real.sqrt_div hd.le]
    have e7 : Real.sqrt (1 + v - c) * Real.sqrt (1 + v - c) = 1 + v - c := Real.mul_self_sqrt hd.le
    have h6 : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv0).ne'
    have h9 : Real.sqrt (2 + v) ≠ 0 := (Real.sqrt_pos.mpr h2v).ne'
    have h10 : Real.sqrt (1 + v - c) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    field_simp
    rw [sq (Real.sqrt _), e7]
  · rw [c2, q2]; positivity
  · rw [c1, q1]; positivity

lemma one_sample_le (η : ℝ) (hη : η ≠ 0) (A B : Mat n n)
    (hA : frobeniusInner A A = 1) (hB : frobeniusInner B B = 1)
    (h0 : 0 ≤ frobeniusInner A B) (h1 : frobeniusInner A B ≤ 1) :
    ∫⁻ x, lr η A x * lr η B x ∂nullOne n η
      ≤ (ENNReal.ofReal (1 - frobeniusInner A B))⁻¹ := by
  rw [one_sample η hη A B hA hB h0 h1]
  rcases h1.lt_or_eq with h | h
  · have hd : 0 < 1 - frobeniusInner A B := by linarith
    rw [← ENNReal.ofReal_inv_of_pos hd]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv : 0 ≤ η ^ 2 := sq_nonneg _
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hd]
    nlinarith
  · rw [h]; simp

/-! ### Product measures with densities -/

lemma pi_withDensity' {α : Type*} [MeasurableSpace α] (T : ℕ) (ν : Measure α) [SigmaFinite ν]
    (ℓ : α → ℝ≥0∞) (hℓ : Measurable ℓ) [IsProbabilityMeasure (ν.withDensity ℓ)] :
    Measure.pi (fun _ : Fin T => ν.withDensity ℓ)
      = (Measure.pi (fun _ : Fin T => ν)).withDensity (fun s => ∏ t, ℓ (s t)) := by
  refine Measure.pi_eq fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi]
  have hm : Measurable (fun s : Fin T → α => ∏ t, ℓ (s t)) :=
    Finset.measurable_prod _ fun t _ => hℓ.comp (measurable_pi_apply t)
  -- write both sides as products
  have hR : ∀ i, (ν.withDensity ℓ) (S i) = ∫⁻ x, ℓ x ∂ν.restrict (S i) :=
    fun i => withDensity_apply _ (hS i)
  simp only [hR]
  have key : ∀ (k : ℕ) (μ : Fin k → Measure α) [∀ i, SigmaFinite (μ i)],
      ∫⁻ s, ∏ t, ℓ (s t) ∂Measure.pi μ = ∏ t, ∫⁻ x, ℓ x ∂μ t := by
    intro k
    induction k with
    | zero => intro μ _; simp
    | succ k ih =>
      intro μ _
      have h := (measurePreserving_piFinSuccAbove μ 0).symm
      have hmk : Measurable (fun s : Fin (k+1) → α => ∏ t, ℓ (s t)) :=
        Finset.measurable_prod _ fun t _ => hℓ.comp (measurable_pi_apply t)
      rw [← h.lintegral_comp hmk]
      have e : ∀ p : α × (Fin k → α),
          (∏ t, ℓ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => α) 0).symm p t))
            = ℓ p.1 * ∏ t, ℓ (p.2 t) := by
        intro p
        have : ∀ t, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => α) 0).symm p t
            = (Fin.cons p.1 p.2 : Fin (k+1) → α) t := by
          intro t
          show (Fin.insertNth 0 p.1 p.2 : Fin (k+1) → α) t = _
          rw [Fin.insertNth_zero']
        simp only [this]
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      simp only [e]
      rw [lintegral_prod_mul (f := ℓ) (g := fun q : Fin k → α => ∏ t, ℓ (q t)) hℓ.aemeasurable
        (Finset.measurable_prod _ fun t _ => hℓ.comp (measurable_pi_apply t)).aemeasurable,
        ih, Fin.prod_univ_succ]
      simp only [Fin.succAbove_zero]
  exact key T (fun i => ν.restrict (S i))

/-! ### The smoothed second-moment inequality -/

abbrev Samples (n T : ℕ) := Fin T → Observation n n

noncomputable abbrev base (n T : ℕ) : Measure ((Fin T → Mat n n) × (Fin T → ℝ)) :=
  (Measure.pi (fun _ : Fin T => fullGaussian n n)).prod (gam T)

def altMap {n T : ℕ} (η : ℝ) (A : Mat n n) (p : (Fin T → Mat n n) × (Fin T → ℝ)) : Samples n T :=
  fun t => (p.1 t, frobeniusInner A (p.1 t) + η * p.2 t)

def nullMap {n T : ℕ} (s : ℝ) (p : (Fin T → Mat n n) × (Fin T → ℝ)) : Samples n T :=
  fun t => (p.1 t, s * p.2 t)

lemma measurable_altMap {n T : ℕ} (η : ℝ) :
    Measurable (fun q : Mat n n × ((Fin T → Mat n n) × (Fin T → ℝ)) => altMap η q.1 q.2) := by
  refine measurable_pi_iff.mpr fun t => ?_
  have h1 : Measurable (fun q : Mat n n × ((Fin T → Mat n n) × (Fin T → ℝ)) => q.2.1 t) :=
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have h2 : Measurable (fun q : Mat n n × ((Fin T → Mat n n) × (Fin T → ℝ)) => q.2.2 t) :=
    (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
  exact h1.prodMk ((measurable_frob measurable_fst h1).add (h2.const_mul η))

lemma measurable_nullMap {n T : ℕ} (s : ℝ) : Measurable (nullMap (n := n) (T := T) s) := by
  refine measurable_pi_iff.mpr fun t => ?_
  exact ((measurable_pi_apply t).comp measurable_fst).prodMk
    (measurable_const.mul ((measurable_pi_apply t).comp measurable_snd))

lemma map_zip {n T : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure.pi (fun _ : Fin T => (fullGaussian n n).prod ν)
      = Measure.map (fun p : (Fin T → Mat n n) × (Fin T → ℝ) => fun t => (p.1 t, p.2 t))
          ((Measure.pi (fun _ : Fin T => fullGaussian n n)).prod
            (Measure.pi (fun _ : Fin T => ν))) :=
  ((measurePreserving_arrowProdEquivProdArrow (Mat n n) ℝ (Fin T)
    (fun _ => fullGaussian n n) (fun _ => ν)).symm).map_eq.symm

lemma pi_altOne {n T : ℕ} (η : ℝ) (A : Mat n n) :
    Measure.pi (fun _ : Fin T => altOne η A) = Measure.map (altMap η A) (base n T) := by
  have hg : Measurable (fun p : Mat n n × ℝ => (p.1, frobeniusInner A p.1 + η * p.2)) :=
    measurable_altOne_map η A
  have : IsProbabilityMeasure (Measure.map (fun p : Mat n n × ℝ =>
      (p.1, frobeniusInner A p.1 + η * p.2)) ((fullGaussian n n).prod (gaussianReal 0 1))) :=
    altOne_prob η A
  unfold altOne
  rw [← Measure.pi_map_pi (μ := fun _ : Fin T => (fullGaussian n n).prod (gaussianReal 0 1))
    (f := fun _ => fun p : Mat n n × ℝ => (p.1, frobeniusInner A p.1 + η * p.2))
    (fun _ => hg.aemeasurable), map_zip, Measure.map_map]
  · rfl
  · exact measurable_pi_iff.mpr fun t => hg.comp (measurable_pi_apply t)
  · exact measurable_pi_iff.mpr fun t =>
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd)

lemma pi_nullOne {n T : ℕ} (η : ℝ) :
    Measure.pi (fun _ : Fin T => nullOne n η)
      = Measure.map (nullMap (Real.sqrt (1 + η ^ 2))) (base n T) := by
  set s := Real.sqrt (1 + η ^ 2) with hs
  have hmap : gaussianReal 0 (1 + η ^ 2).toNNReal = (gaussianReal 0 1).map (fun x => s * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [hs, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + η ^ 2),
        Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 1 + η ^ 2)]
  have hg : Measurable (fun p : Mat n n × ℝ => (p.1, s * p.2)) :=
    measurable_fst.prodMk (measurable_snd.const_mul s)
  have h1 : nullOne n η = Measure.map (fun p : Mat n n × ℝ => (p.1, s * p.2))
      ((fullGaussian n n).prod (gaussianReal 0 1)) := by
    unfold nullOne
    rw [hmap]
    conv_lhs => arg 1; rw [← Measure.map_id (μ := fullGaussian n n)]
    rw [Measure.map_prod_map _ _ measurable_id (by fun_prop)]
    rfl
  have : IsProbabilityMeasure (Measure.map (fun p : Mat n n × ℝ => (p.1, s * p.2))
      ((fullGaussian n n).prod (gaussianReal 0 1))) :=
    Measure.isProbabilityMeasure_map hg.aemeasurable
  rw [h1, ← Measure.pi_map_pi (μ := fun _ : Fin T => (fullGaussian n n).prod (gaussianReal 0 1))
    (f := fun _ => fun p : Mat n n × ℝ => (p.1, s * p.2))
    (fun _ => hg.aemeasurable), map_zip, Measure.map_map]
  · rfl
  · exact measurable_pi_iff.mpr fun t => hg.comp (measurable_pi_apply t)
  · exact measurable_pi_iff.mpr fun t =>
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd)

lemma two_mul_le_sq_add_sq (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have := two_mul_le_add_sq a b
  rw [mul_assoc] at this
  exact_mod_cast this

attribute [local irreducible] lr nullOne altOne

noncomputable def Lr {n T : ℕ} (η : ℝ) (A : Mat n n) (s : Samples n T) : ℝ≥0∞ :=
  ∏ t, lr η A (s t)

lemma measurable_Lr {n T : ℕ} (η : ℝ) :
    Measurable (fun q : Mat n n × Samples n T => Lr η q.1 q.2) := by
  unfold Lr
  refine Finset.measurable_prod _ fun t _ => ?_
  have h : Measurable (fun q : Mat n n × Samples n T => (q.1, q.2 t)) :=
    measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd)
  exact (measurable_lr η).comp h

lemma smoothed {n T : ℕ} (prior : Measure (Mat n n)) [IsProbabilityMeasure prior]
    (η : ℝ) (hη : η ≠ 0)
    (h1 : ∀ᵐ A ∂prior, frobeniusInner A A = 1)
    (hc : ∀ᵐ A ∂prior, ∀ᵐ B ∂prior, 0 ≤ frobeniusInner A B ∧ frobeniusInner A B ≤ 1)
    (f : Samples n T → ℝ≥0∞) (hf : Measurable f) :
    2 * ∫⁻ A, ∫⁻ p, f (altMap η A p) ∂base n T ∂prior
      ≤ (∫⁻ p, f (nullMap (Real.sqrt (1 + η ^ 2)) p) ^ 2 ∂base n T)
        + ∫⁻ A, ∫⁻ B, (ENNReal.ofReal (1 - frobeniusInner A B))⁻¹ ^ T ∂prior ∂prior := by
  set Q : Measure (Samples n T) := Measure.pi (fun _ : Fin T => nullOne n η) with hQ
  have hLm : Measurable (fun q : Mat n n × Samples n T => Lr η q.1 q.2) := measurable_Lr η
  have hLm1 : ∀ A, Measurable (Lr η A) := fun A =>
    hLm.comp (measurable_const.prodMk measurable_id)
  set L : Samples n T → ℝ≥0∞ := fun s => ∫⁻ A, Lr η A s ∂prior with hL
  have hLmeas : Measurable L := hLm.lintegral_prod_left'
  have halt : ∀ A, ∫⁻ p, f (altMap η A p) ∂base n T = ∫⁻ s, Lr η A s * f s ∂Q := by
    intro A
    have hm : Measurable (altMap (T := T) η A) :=
      (measurable_altMap η).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_map hf hm, ← pi_altOne]
    have hp : IsProbabilityMeasure ((nullOne n η).withDensity (lr η A)) := by
      rw [← altOne_eq η hη A]; infer_instance
    have hlr : Measurable (lr η A) :=
      (measurable_lr η).comp (measurable_const.prodMk measurable_id)
    rw [altOne_eq η hη A, pi_withDensity' T (nullOne n η) (lr η A) hlr,
      lintegral_withDensity_eq_lintegral_mul _ (show Measurable (fun s : Samples n T =>
        ∏ t, lr η A (s t)) by have := hLm1 A; unfold Lr at this; exact this) hf]
    unfold Lr
    rfl
  have hnull : ∫⁻ p, f (nullMap (Real.sqrt (1 + η ^ 2)) p) ^ 2 ∂base n T = ∫⁻ s, f s ^ 2 ∂Q := by
    rw [hQ, pi_nullOne, lintegral_map (hf.pow_const 2) (measurable_nullMap _)]
  have hLf : ∫⁻ A, ∫⁻ p, f (altMap η A p) ∂base n T ∂prior = ∫⁻ s, f s * L s ∂Q := by
    simp only [halt]
    have hj : Measurable (Function.uncurry fun A s => Lr η A s * f s) :=
      hLm.mul (hf.comp measurable_snd)
    rw [lintegral_lintegral_swap hj.aemeasurable]
    refine lintegral_congr fun s => ?_
    have hms : Measurable (fun A => Lr η A s) := hLm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const _ hms, mul_comm]
  have hL2 : ∫⁻ s, L s ^ 2 ∂Q ≤
      ∫⁻ A, ∫⁻ B, (ENNReal.ofReal (1 - frobeniusInner A B))⁻¹ ^ T ∂prior ∂prior := by
    have e1 : ∀ s, L s ^ 2 = ∫⁻ A, ∫⁻ B, Lr η A s * Lr η B s ∂prior ∂prior := by
      intro s
      have hms : Measurable (fun A => Lr η A s) := hLm.comp (measurable_id.prodMk measurable_const)
      rw [sq, hL]
      simp only
      rw [← lintegral_mul_const _ hms]
      exact lintegral_congr fun A => (lintegral_const_mul _ hms).symm
    have hj3 : Measurable (fun q : (Samples n T × Mat n n) × Mat n n =>
        Lr η q.1.2 q.1.1 * Lr η q.2 q.1.1) :=
      by
        have g1 : Measurable (fun q : (Samples n T × Mat n n) × Mat n n => (q.1.2, q.1.1)) :=
          (measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)
        have g2 : Measurable (fun q : (Samples n T × Mat n n) × Mat n n => (q.2, q.1.1)) :=
          measurable_snd.prodMk (measurable_fst.comp measurable_fst)
        exact (hLm.comp g1).mul (hLm.comp g2)
    have hj2 : Measurable (Function.uncurry fun (s : Samples n T) (A : Mat n n) =>
        ∫⁻ B, Lr η A s * Lr η B s ∂prior) := hj3.lintegral_prod_right'
    rw [lintegral_congr e1, lintegral_lintegral_swap hj2.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [h1, hc] with A hA hAc
    have hj4 : Measurable (Function.uncurry fun (s : Samples n T) (B : Mat n n) =>
        Lr η A s * Lr η B s) :=
      ((hLm1 A).comp measurable_fst).mul (hLm.comp (measurable_snd.prodMk measurable_fst))
    rw [lintegral_lintegral_swap hj4.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [h1, hAc] with B hB hAB
    have hlrA : Measurable (lr η A) :=
      (measurable_lr η).comp (measurable_const.prodMk measurable_id)
    have hlrB : Measurable (lr η B) :=
      (measurable_lr η).comp (measurable_const.prodMk measurable_id)
    have e2 : ∫⁻ s, Lr η A s * Lr η B s ∂Q = (∫⁻ x, lr η A x * lr η B x ∂nullOne n η) ^ T := by
      have : ∀ s, Lr η A s * Lr η B s = ∏ t : Fin T, (lr η A (s t) * lr η B (s t)) :=
        fun s => by unfold Lr; exact (Finset.prod_mul_distrib).symm
      simp only [this]
      rw [hQ, lintegral_pi_prod (fun _ : Fin T => nullOne n η) (fun _ x => lr η A x * lr η B x)
        (fun _ => hlrA.mul hlrB), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [e2]
    exact pow_le_pow_left' (one_sample_le η hη A B hA hB hAB.1 hAB.2) T
  rw [hLf, hnull]
  calc 2 * ∫⁻ s, f s * L s ∂Q = ∫⁻ s, 2 * (f s * L s) ∂Q :=
        (lintegral_const_mul _ (hf.mul hLmeas)).symm
    _ ≤ ∫⁻ s, (f s ^ 2 + L s ^ 2) ∂Q := lintegral_mono fun s => two_mul_le_sq_add_sq _ _
    _ = (∫⁻ s, f s ^ 2 ∂Q) + ∫⁻ s, L s ^ 2 ∂Q := lintegral_add_left (hf.pow_const 2) _
    _ ≤ _ := by gcongr

/-! ### Removing the smoothing -/

lemma limit_ineq {n T : ℕ} (prior : Measure (Mat n n)) [IsProbabilityMeasure prior]
    (h1 : ∀ᵐ A ∂prior, frobeniusInner A A = 1)
    (hc : ∀ᵐ A ∂prior, ∀ᵐ B ∂prior, 0 ≤ frobeniusInner A B ∧ frobeniusInner A B ≤ 1)
    (f : Samples n T → ℝ) (hfc : Continuous f) (K : ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfK : ∀ x, f x ≤ K) :
    2 * ∫⁻ A, ∫⁻ p, ENNReal.ofReal (f (altMap 0 A p)) ∂base n T ∂prior
      ≤ (∫⁻ p, ENNReal.ofReal (f (nullMap 1 p)) ^ 2 ∂base n T)
        + ∫⁻ A, ∫⁻ B, (ENNReal.ofReal (1 - frobeniusInner A B))⁻¹ ^ T ∂prior ∂prior := by
  set η : ℕ → ℝ := fun k => 1 / ((k:ℝ) + 1) with hη
  have hη0 : ∀ k, η k ≠ 0 := fun k => by simp only [hη]; positivity
  have hηt : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set F : Samples n T → ℝ≥0∞ := fun s => ENNReal.ofReal (f s) with hF
  have hFc : Continuous F := ENNReal.continuous_ofReal.comp hfc
  have hFm : Measurable F := hFc.measurable
  have hFK : ∀ s, F s ≤ ENNReal.ofReal K := fun s => ENNReal.ofReal_le_ofReal (hfK s)
  set R := ∫⁻ A, ∫⁻ B, (ENNReal.ofReal (1 - frobeniusInner A B))⁻¹ ^ T ∂prior ∂prior with hR
  have hsm : ∀ k, 2 * ∫⁻ A, ∫⁻ p, F (altMap (η k) A p) ∂base n T ∂prior
      ≤ (∫⁻ p, F (nullMap (Real.sqrt (1 + η k ^ 2)) p) ^ 2 ∂base n T) + R :=
    fun k => smoothed prior (η k) (hη0 k) h1 hc F hFm
  have hcont_alt : ∀ (A : Mat n n) (p : (Fin T → Mat n n) × (Fin T → ℝ)),
      Continuous (fun e : ℝ => F (altMap e A p)) := by
    intro A p
    refine hFc.comp (continuous_pi fun t => ?_)
    exact continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const))
  have hcont_null : ∀ (p : (Fin T → Mat n n) × (Fin T → ℝ)),
      Continuous (fun e : ℝ => F (nullMap (Real.sqrt (1 + e ^ 2)) p) ^ 2) := by
    intro p
    refine (ENNReal.continuous_pow 2).comp (hFc.comp (continuous_pi fun t => ?_))
    refine continuous_const.prodMk ((Continuous.sqrt ?_).mul continuous_const)
    exact continuous_const.add (continuous_id.pow 2)
  have hmj : ∀ e : ℝ, Measurable (fun q : Mat n n × ((Fin T → Mat n n) × (Fin T → ℝ)) =>
      F (altMap e q.1 q.2)) := fun e => hFm.comp (measurable_altMap e)
  have hbig : ∀ g : Mat n n × ((Fin T → Mat n n) × (Fin T → ℝ)) → ℝ≥0∞, Measurable g →
      ∫⁻ A, ∫⁻ p, g (A, p) ∂base n T ∂prior = ∫⁻ q, g q ∂prior.prod (base n T) :=
    fun g hg => (lintegral_prod g hg.aemeasurable).symm
  have hL : Tendsto (fun k => 2 * ∫⁻ A, ∫⁻ p, F (altMap (η k) A p) ∂base n T ∂prior) atTop
      (𝓝 (2 * ∫⁻ A, ∫⁻ p, F (altMap 0 A p) ∂base n T ∂prior)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofNat_ne_top)
    have e : ∀ e : ℝ, ∫⁻ A, ∫⁻ p, F (altMap e A p) ∂base n T ∂prior
        = ∫⁻ q, F (altMap e q.1 q.2) ∂prior.prod (base n T) := fun e => hbig _ (hmj e)
    simp only [e]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal K)
      (fun k => hmj (η k)) (fun k => ae_of_all _ fun q => hFK _) (by simp) (ae_of_all _ fun q => ?_)
    exact ((hcont_alt q.1 q.2).tendsto 0).comp hηt
  have hRt : Tendsto (fun k => (∫⁻ p, F (nullMap (Real.sqrt (1 + η k ^ 2)) p) ^ 2 ∂base n T) + R)
      atTop (𝓝 ((∫⁻ p, F (nullMap 1 p) ^ 2 ∂base n T) + R)) := by
    refine Tendsto.add_const R ?_
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal K ^ 2)
      (fun k => (hFm.comp (measurable_nullMap _)).pow_const 2)
      (fun k => ae_of_all _ fun q => pow_le_pow_left' (hFK _) 2) ?_ (ae_of_all _ fun q => ?_)
    · simp [ENNReal.pow_ne_top]
    · have h := ((hcont_null q).tendsto 0).comp hηt
      have : Real.sqrt (1 + (0:ℝ) ^ 2) = 1 := by norm_num
      rw [this] at h
      exact h
  exact le_of_tendsto_of_tendsto' hL hRt hsm

/-! ### From the variational inequality to chi-square -/

lemma chiSquared_of_variational {α : Type} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (M : ℝ) (hM : 1 ≤ M)
    (h : ∀ (f : α → ℝ) (K : ℝ), Continuous f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ K) →
      2 * ∫ x, f x ∂P ≤ (∫ x, f x ^ 2 ∂Q) + M) :
    chiSquared P Q ≤ ENNReal.ofReal (M - 1) := by
  have hM0 : 0 ≤ M := by linarith
  have bint : ∀ (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (K : ℝ), Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ K) → Integrable f μ := by
    intro μ _ f K hf h0 hK
    refine Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact hK x
  have sqint : ∀ (f : α → ℝ) (K : ℝ), Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ K) →
      Integrable (fun x => f x ^ 2) Q := fun f K hf h0 hK =>
    bint Q _ (K ^ 2) (hf.pow_const 2) (fun x => sq_nonneg _)
      (fun x => pow_le_pow_left₀ (h0 x) (hK x) 2)
  -- extension to bounded measurable functions
  have hm : ∀ (f : α → ℝ) (K : ℝ), 0 ≤ K → Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ K) →
      2 * ∫ x, f x ∂P ≤ (∫ x, f x ^ 2 ∂Q) + M := by
    intro f K hK0 hf h0 hK
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := ε / (2 * K + 2) with hδ
    have hδ0 : 0 < δ := by positivity
    have hfi : Integrable f (P + Q) := bint _ f K hf h0 hK
    obtain ⟨g, hg, hgi⟩ := hfi.exists_boundedContinuous_integral_sub_le hδ0
    set g' : α → ℝ := fun x => min (max (g x) 0) K with hg'
    have hg'c : Continuous g' := (g.continuous.max continuous_const).min continuous_const
    have g0 : ∀ x, 0 ≤ g' x := fun x => le_min (le_max_right _ _) hK0
    have gK : ∀ x, g' x ≤ K := fun x => min_le_right _ _
    have hclose : ∀ x, |f x - g' x| ≤ ‖f x - g x‖ := by
      intro x
      rw [Real.norm_eq_abs]
      have e : f x = min (max (f x) 0) K := by rw [max_eq_left (h0 x), min_eq_left (hK x)]
      conv_lhs => rw [e]
      refine le_trans (abs_min_sub_min_le_max _ _ _ _) (max_le ?_ (by simp))
      exact abs_max_sub_max_le_abs _ _ _
    have hfg : Integrable (fun x => ‖f x - g x‖) (P + Q) := (hfi.sub hgi).norm
    have hfgP : Integrable (fun x => ‖f x - g x‖) P :=
      hfg.mono_measure (Measure.le_add_right le_rfl)
    have hfgQ : Integrable (fun x => ‖f x - g x‖) Q :=
      hfg.mono_measure (Measure.le_add_left le_rfl)
    have hsum : (∫ x, ‖f x - g x‖ ∂P) + (∫ x, ‖f x - g x‖ ∂Q) ≤ δ := by
      rw [← integral_add_measure hfgP hfgQ]; exact hg
    have hPnn : 0 ≤ ∫ x, ‖f x - g x‖ ∂P := integral_nonneg fun x => norm_nonneg _
    have hQnn : 0 ≤ ∫ x, ‖f x - g x‖ ∂Q := integral_nonneg fun x => norm_nonneg _
    have e1 : (∫ x, f x ∂P) ≤ (∫ x, g' x ∂P) + ∫ x, ‖f x - g x‖ ∂P := by
      rw [← integral_add (bint P g' K hg'c.measurable g0 gK) hfgP]
      refine integral_mono (bint P f K hf h0 hK)
        ((bint P g' K hg'c.measurable g0 gK).add hfgP) fun x => ?_
      have := (abs_le.mp (hclose x)).2
      simp only
      linarith
    have e2 : (∫ x, g' x ^ 2 ∂Q) ≤ (∫ x, f x ^ 2 ∂Q) + 2 * K * ∫ x, ‖f x - g x‖ ∂Q := by
      rw [← integral_const_mul, ← integral_add (sqint f K hf h0 hK) (hfgQ.const_mul _)]
      refine integral_mono (sqint g' K hg'c.measurable g0 gK)
        ((sqint f K hf h0 hK).add (hfgQ.const_mul _)) fun x => ?_
      have h3 := abs_le.mp (hclose x)
      have h4 : g' x ^ 2 - f x ^ 2 = (g' x - f x) * (g' x + f x) := by ring
      have h5 : (g' x - f x) * (g' x + f x) ≤ ‖f x - g x‖ * (2 * K) :=
        mul_le_mul (by linarith [h3.1]) (by linarith [gK x, hK x])
          (add_nonneg (g0 x) (h0 x)) (norm_nonneg _)
      simp only
      linarith
    have e3 := h g' K hg'c g0 gK
    have e4 : 2 * (∫ x, ‖f x - g x‖ ∂P) + 2 * K * (∫ x, ‖f x - g x‖ ∂Q) ≤ ε := by
      have h6 : (2 * K + 2) * δ = ε := by rw [hδ]; field_simp
      have h7 : (2 * K + 2) * ((∫ x, ‖f x - g x‖ ∂P) + ∫ x, ‖f x - g x‖ ∂Q) ≤ ε := by
        rw [← h6]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
      nlinarith [mul_nonneg hK0 hPnn]
    linarith
  have hac : P ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hQS => ?_
    have key : ∀ t : ℝ, 0 ≤ t → 2 * (t * P.real S) ≤ M := by
      intro t ht
      have h8 := hm (S.indicator fun _ => t) t ht (measurable_const.indicator hS)
        (fun x => Set.indicator_nonneg (fun _ _ => ht) x)
        (fun x => Set.indicator_le_self' (fun _ _ => ht) x)
      have h9 : ∫ x, S.indicator (fun _ => t) x ∂P = t * P.real S := by
        rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
      have h10 : ∫ x, (S.indicator (fun _ => t) x) ^ 2 ∂Q = 0 := by
        have : (fun x => (S.indicator (fun _ => t) x) ^ 2) = S.indicator (fun _ => t ^ 2) := by
          funext x
          by_cases hx : x ∈ S <;> simp [hx]
        rw [this, integral_indicator_const _ hS]
        simp [measureReal_def, hQS]
      rw [h9, h10, zero_add] at h8
      exact h8
    have h11 : P.real S = 0 := by
      by_contra hne
      have hpos : 0 < P.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      have := key ((M + 1) / (2 * P.real S)) (by positivity)
      have e : 2 * ((M + 1) / (2 * P.real S) * P.real S) = M + 1 := by field_simp
      rw [e] at this
      linarith
    exact (measureReal_eq_zero_iff).mp h11
  set r : α → ℝ := fun x => (P.rnDeriv Q x).toReal with hr
  have hrm : Measurable r := (Measure.measurable_rnDeriv P Q).ennreal_toReal
  have hr0 : ∀ x, 0 ≤ r x := fun x => ENNReal.toReal_nonneg
  have htr : ∀ K : ℕ, ∫ x, min (r x) K ^ 2 ∂Q ≤ M := by
    intro K
    set f : α → ℝ := fun x => min (r x) K with hf
    have hfm : Measurable f := hrm.min measurable_const
    have f0 : ∀ x, 0 ≤ f x := fun x => le_min (hr0 x) (Nat.cast_nonneg K)
    have fK : ∀ x, f x ≤ K := fun x => min_le_right _ _
    have h12 := hm f K (Nat.cast_nonneg K) hfm f0 fK
    have h13 : ∫ x, f x ∂P = ∫ x, r x * f x ∂Q := by
      rw [← integral_rnDeriv_smul hac (f := f)]
      rfl
    have h14 : (∫ x, f x ^ 2 ∂Q) ≤ ∫ x, f x ∂P := by
      rw [h13]
      have hi : Integrable (fun x => r x * f x) Q :=
        (Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q)).mul_bdd (c := K)
          hfm.aestronglyMeasurable (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (f0 x)]; exact fK x)
      refine integral_mono (sqint f K hfm f0 fK) hi fun x => ?_
      show f x ^ 2 ≤ r x * f x
      rw [sq]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (f0 x)
    show ∫ x, f x ^ 2 ∂Q ≤ M
    linarith
  have hlim : ∫⁻ x, ENNReal.ofReal (r x ^ 2) ∂Q ≤ ENNReal.ofReal M := by
    set φ : ℕ → α → ℝ≥0∞ := fun K x => ENNReal.ofReal (min (r x) K ^ 2) with hφ
    have hmono : Monotone φ := by
      intro a b hab x
      refine ENNReal.ofReal_le_ofReal ?_
      refine pow_le_pow_left₀ (le_min (hr0 x) (Nat.cast_nonneg a)) ?_ 2
      exact min_le_min le_rfl (Nat.cast_le.mpr hab)
    have hsup : ∀ x, ENNReal.ofReal (r x ^ 2) = ⨆ K, φ K x := by
      intro x
      refine le_antisymm ?_ (iSup_le fun K => ENNReal.ofReal_le_ofReal ?_)
      · obtain ⟨K, hK⟩ := exists_nat_ge (r x)
        refine le_iSup_of_le K ?_
        simp only [hφ, min_eq_left hK, le_refl]
      · exact pow_le_pow_left₀ (le_min (hr0 x) (Nat.cast_nonneg K)) (min_le_left _ _) 2
    rw [lintegral_congr hsup, lintegral_iSup (fun K => ((hrm.min measurable_const).pow_const
      2).ennreal_ofReal) hmono]
    refine iSup_le fun K => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (sqint (fun x => min (r x) K) K
      (hrm.min measurable_const) (fun x => le_min (hr0 x) (Nat.cast_nonneg K))
      (fun x => min_le_right _ _)) (ae_of_all _ fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (htr K)
  have hr2m : Measurable (fun x => r x ^ 2) := hrm.pow_const 2
  have hr2 : Integrable (fun x => r x ^ 2) Q := by
    refine ⟨hr2m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact lt_of_le_of_lt hlim ENNReal.ofReal_lt_top
  have hr2le : ∫ x, r x ^ 2 ∂Q ≤ M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hr2 (ae_of_all _ fun x => sq_nonneg _)] at hlim
    exact (ENNReal.ofReal_le_ofReal_iff hM0).mp hlim
  have hri : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hr1 : ∫ x, r x ∂Q = 1 := by
    rw [hr, Measure.integral_toReal_rnDeriv hac, probReal_univ]
  have hexp : (fun x => (r x - 1) ^ 2) = fun x => r x ^ 2 - 2 * r x + 1 := by
    funext x; ring
  have hsi : Integrable (fun x => (r x - 1) ^ 2) Q := by
    rw [hexp]; exact (hr2.sub (hri.const_mul 2)).add (integrable_const 1)
  have hval : ∫ x, (r x - 1) ^ 2 ∂Q = (∫ x, r x ^ 2 ∂Q) - 1 := by
    have h15 : Integrable (fun x => r x ^ 2 - 2 * r x) Q := hr2.sub (hri.const_mul 2)
    rw [hexp, integral_add h15 (integrable_const 1), integral_sub hr2 (hri.const_mul 2),
      integral_const_mul, hr1, integral_const, probReal_univ]
    simp
    ring
  unfold chiSquared
  rw [if_pos hac]
  show ∫⁻ x, ENNReal.ofReal ((r x - 1) ^ 2) ∂Q ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hsi (ae_of_all _ fun x => sq_nonneg _), hval]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Identification of the two experiments -/

lemma measurable_priorMap {n T : ℕ} :
    Measurable (fun p : Mat n n × (Fin T → Mat n n) =>
      fun t => (p.2 t, frobeniusInner p.1 (p.2 t))) := by
  refine measurable_pi_iff.mpr fun t => ?_
  have h : Measurable (fun p : Mat n n × (Fin T → Mat n n) => p.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  exact h.prodMk (measurable_frob measurable_fst h)

instance priorSamples_prob {n : ℕ} (prior : Measure (Mat n n)) [IsProbabilityMeasure prior]
    (T : ℕ) : IsProbabilityMeasure (priorSamples prior T) :=
  Measure.isProbabilityMeasure_map measurable_priorMap.aemeasurable

instance nullSamples_prob (n T : ℕ) : IsProbabilityMeasure (nullSamples n T) := by
  unfold nullSamples; infer_instance

lemma lintegral_base_fst {n T : ℕ} (g : (Fin T → Mat n n) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ p, g p.1 ∂base n T = ∫⁻ X, g X ∂Measure.pi (fun _ : Fin T => fullGaussian n n) := by
  rw [lintegral_prod (fun p : (Fin T → Mat n n) × (Fin T → ℝ) => g p.1)
    (hg.comp measurable_fst).aemeasurable]
  simp

lemma lintegral_priorSamples {n T : ℕ} (prior : Measure (Mat n n)) [IsProbabilityMeasure prior]
    (F : Samples n T → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ s, F s ∂priorSamples prior T
      = ∫⁻ A, ∫⁻ p, F (altMap 0 A p) ∂base n T ∂prior := by
  unfold priorSamples
  rw [lintegral_map hF measurable_priorMap,
    lintegral_prod (fun p : Mat n n × (Fin T → Mat n n) =>
      F (fun t => (p.2 t, frobeniusInner p.1 (p.2 t)))) (hF.comp measurable_priorMap).aemeasurable]
  refine lintegral_congr fun A => ?_
  have hm : Measurable (fun X : Fin T → Mat n n => F (fun t => (X t, frobeniusInner A (X t)))) :=
    hF.comp (measurable_priorMap.comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_base_fst _ hm]
  refine lintegral_congr fun p => ?_
  congr 1
  funext t
  simp [altMap]

lemma nullSamples_eq (n T : ℕ) : nullSamples n T = Measure.map (nullMap 1) (base n T) := by
  have h : nullSamples n T = Measure.pi (fun _ : Fin T => nullOne n 0) := by
    unfold nullSamples nullOne
    norm_num
  rw [h, pi_nullOne]
  norm_num

/-- Main tool: a bound on the pairwise moment gives the chi-square bound. -/
lemma chi_le {n T : ℕ} (prior : Measure (Mat n n)) [IsProbabilityMeasure prior]
    (M : ℝ) (hM : 1 ≤ M)
    (h1 : ∀ᵐ A ∂prior, frobeniusInner A A = 1)
    (hc : ∀ᵐ A ∂prior, ∀ᵐ B ∂prior, 0 ≤ frobeniusInner A B ∧ frobeniusInner A B ≤ 1)
    (hint : ∫⁻ A, ∫⁻ B, (ENNReal.ofReal (1 - frobeniusInner A B))⁻¹ ^ T ∂prior ∂prior
      ≤ ENNReal.ofReal M) :
    chiSquared (priorSamples prior T) (nullSamples n T) ≤ ENNReal.ofReal (M - 1) := by
  refine chiSquared_of_variational _ _ M hM fun f K hfc hf0 hfK => ?_
  have hfm : Measurable f := hfc.measurable
  have hlim := limit_ineq prior h1 hc f hfc K hf0 hfK
  have hFm : Measurable (fun s => ENNReal.ofReal (f s)) := hfm.ennreal_ofReal
  have hP : ∫⁻ A, ∫⁻ p, ENNReal.ofReal (f (altMap 0 A p)) ∂base n T ∂prior
      = ∫⁻ s, ENNReal.ofReal (f s) ∂priorSamples prior T :=
    (lintegral_priorSamples prior _ hFm).symm
  have hQ : ∫⁻ p, ENNReal.ofReal (f (nullMap 1 p)) ^ 2 ∂base n T
      = ∫⁻ s, ENNReal.ofReal (f s ^ 2) ∂nullSamples n T := by
    rw [nullSamples_eq, lintegral_map (hfm.pow_const 2).ennreal_ofReal (measurable_nullMap 1)]
    exact lintegral_congr fun p => (ENNReal.ofReal_pow (hf0 _) 2).symm
  rw [hP, hQ] at hlim
  have hbd : ∀ (μ : Measure (Samples n T)) [IsFiniteMeasure μ] (g : Samples n T → ℝ) (C : ℝ),
      Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ C) → Integrable g μ := by
    intro μ _ g C hg h0 hC
    refine Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact hC x
  have i1 : Integrable f (priorSamples prior T) := hbd _ f K hfm hf0 hfK
  have i2 : Integrable (fun s => f s ^ 2) (nullSamples n T) :=
    hbd _ _ (K ^ 2) (hfm.pow_const 2) (fun x => sq_nonneg _)
      (fun x => pow_le_pow_left₀ (hf0 x) (hfK x) 2)
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ hf0),
    ← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun x => sq_nonneg _)] at hlim
  have hMint := le_trans hlim (add_le_add_right hint _)
  have n1 : 0 ≤ ∫ s, f s ∂priorSamples prior T := integral_nonneg hf0
  have n2 : 0 ≤ ∫ s, f s ^ 2 ∂nullSamples n T := integral_nonneg fun x => sq_nonneg _
  have hM0 : 0 ≤ M := by linarith
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add n2 hM0] at hMint
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg n2 hM0)).mp hMint

/-- The numerical bound used by both priors. -/
lemma numeric (n T : ℕ) (hT1 : 1 ≤ T) (hT : (T : ℝ) ≤ (1 / 100) * n) :
    ∃ m : ℕ, n = m + 2 ∧ 2 * T < m ∧
      (m : ℝ) / (m - 2 * T) ≤ 1 + 4 * T / n ∧ 1 ≤ (m : ℝ) / (m - 2 * T) := by
  have h100 : 100 * T ≤ n := by
    have : (100 * T : ℝ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨m, rfl, by omega, ?_⟩
  have h1 : (1:ℝ) ≤ T := by exact_mod_cast hT1
  have h2 : (100 : ℝ) * T ≤ m + 2 := by exact_mod_cast h100
  have hd : (0:ℝ) < (m:ℝ) - 2 * T := by linarith
  have e : (m : ℝ) / (m - 2 * T) = 1 + 2 * T / (m - 2 * T) := by
    field_simp
    ring
  constructor
  · rw [e]
    have : 2 * (T:ℝ) / (m - 2 * T) ≤ 4 * T / ((m + 2 : ℕ) : ℝ) := by
      push_cast
      rw [div_le_div_iff₀ hd (by positivity)]
      nlinarith
    linarith
  · rw [e]
    have : 0 ≤ 2 * (T:ℝ) / (m - 2 * T) := div_nonneg (by positivity) hd.le
    linarith

end MatrixSenseRank.Testing.Supplement.Dev.LB
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace MatrixSenseRank.Testing.Supplement.Dev.L9

open MatrixSenseRank.Testing.Supplement.Dev.LB

variable {n : ℕ}

/-! ### A rotation-invariant law on the unit sphere is unique -/

lemma sphere_unique {n : ℕ} (μ ν : Measure (E n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ O : E n ≃ₗᵢ[ℝ] E n, μ.map O = μ) (hν : ∀ O : E n ≃ₗᵢ[ℝ] E n, ν.map O = ν)
    (sμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (sν : ∀ᵐ x ∂ν, ‖x‖ = 1) : μ = ν := by
  have inv : ∀ (κ : Measure (E n)), (∀ O : E n ≃ₗᵢ[ℝ] E n, κ.map O = κ) →
      ∀ s t : E n, ‖s‖ = ‖t‖ → charFun κ s = charFun κ t := by
    intro κ hκ s t hst
    set O := (ℝ ∙ (s - t))ᗮ.reflection with hO
    have h1 : O s = t := Submodule.reflection_sub hst
    have h2 : charFun (κ.map O) t = charFun κ s := by
      rw [charFun_apply, charFun_apply,
        integral_map O.continuous.measurable.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [← h1, O.inner_map_map]
    rw [← h2, hκ O]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have swap : ∫ w, charFun ν (‖t‖ • w) ∂μ = ∫ v, charFun μ (‖t‖ • v) ∂ν := by
    simp only [charFun_apply]
    rw [integral_integral_swap]
    · refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun w => ?_))
      simp only [real_inner_smul_right]
      rw [real_inner_comm]
    · refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p => ?_)
      · exact Continuous.aestronglyMeasurable (by
          unfold Function.uncurry; fun_prop)
      · simp [Function.uncurry, Complex.norm_exp]
  have hn : ∀ x : E n, ‖x‖ = 1 → ‖‖t‖ • x‖ = ‖t‖ := by
    intro x hx
    rw [norm_smul, norm_norm, hx, mul_one]
  have l : ∫ w, charFun ν (‖t‖ • w) ∂μ = charFun ν t := by
    have : ∀ᵐ w ∂μ, charFun ν (‖t‖ • w) = charFun ν t := by
      filter_upwards [sμ] with w hw using inv ν hν _ _ (hn w hw)
    rw [integral_congr_ae this]; simp
  have r : ∫ v, charFun μ (‖t‖ • v) ∂ν = charFun μ t := by
    have : ∀ᵐ v ∂ν, charFun μ (‖t‖ • v) = charFun μ t := by
      filter_upwards [sν] with v hv using inv μ hμ _ _ (hn v hv)
    rw [integral_congr_ae this]; simp
  rw [← l, ← r, swap]

/-! ### The second direction is uniform on the sphere -/

noncomputable def U (x : E n) : E n := ‖x‖⁻¹ • x

noncomputable def R (p : E n × E n) : E n := U (p.2 - (inner ℝ (U p.1) p.2) • U p.1)

lemma measurable_U : Measurable (U (n := n)) := by unfold U; fun_prop

lemma measurable_R : Measurable (R (n := n)) := by
  unfold R
  have h1 : Measurable (fun p : E n × E n => U p.1) := measurable_U.comp measurable_fst
  have h2 : Measurable (fun p : E n × E n => inner ℝ (U p.1) p.2) := h1.inner measurable_snd
  have h3 : Measurable (fun p : E n × E n => (inner ℝ (U p.1) p.2) • U p.1) := by fun_prop
  exact measurable_U.comp (measurable_snd.sub h3)

lemma U_map (O : E n ≃ₗᵢ[ℝ] E n) (x : E n) : U (O x) = O (U x) := by
  unfold U; rw [O.norm_map, map_smul]

lemma R_map (O : E n ≃ₗᵢ[ℝ] E n) (x y : E n) : R (O x, O y) = O (R (x, y)) := by
  unfold R
  simp only
  rw [U_map, O.inner_map_map, ← map_smul, ← map_sub, U_map]

lemma toLp_unit (g : Fin n → ℝ) : WithLp.toLp 2 (unitDirection g) = U (WithLp.toLp 2 g) := by
  have h : ‖(WithLp.toLp 2 g : E n)‖ = vectorNorm g := by
    rw [EuclideanSpace.norm_eq]
    unfold vectorNorm
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp
  unfold U
  rw [h]
  ext i
  simp [unitDirection, div_eq_inv_mul]

lemma toLp_second (g h : Fin n → ℝ) :
    WithLp.toLp 2 (secondDirection g h) = R (WithLp.toLp 2 g, WithLp.toLp 2 h) := by
  rw [secondDirection_eq, toLp_unit]
  unfold R
  simp only
  congr 1
  rw [← toLp_unit]
  have hi : inner ℝ (WithLp.toLp 2 (unitDirection g) : E n) (WithLp.toLp 2 h)
      = ∑ j, unitDirection g j * h j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [hi]
  ext i
  simp [resid]

lemma norm_eq_one_of_dot (u : Fin n → ℝ) (h : dot u u = 1) : ‖(WithLp.toLp 2 u : E n)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  rw [← h]
  unfold dot
  exact Finset.sum_congr rfl fun i _ => by simp [sq]

lemma gam_toLp : (gam n).map (WithLp.toLp 2) = stdGaussian (E n) := map_pi_eq_stdGaussian

lemma gam_toLp_prod : ((gam n).prod (gam n)).map
    (fun p => ((WithLp.toLp 2 p.1 : E n), (WithLp.toLp 2 p.2 : E n)))
    = (stdGaussian (E n)).prod (stdGaussian (E n)) := by
  rw [← gam_toLp, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rfl

lemma second_uniform (hn : 2 ≤ n) (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p, F (secondDirection p.1 p.2) ∂(gam n).prod (gam n)
      = ∫⁻ g, F (unitDirection g) ∂gam n := by
  set μ := (stdGaussian (E n)).map U with hμ
  set ν := ((stdGaussian (E n)).prod (stdGaussian (E n))).map R with hν
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_U.aemeasurable
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_R.aemeasurable
  have μe : μ = (gam n).map (fun g => WithLp.toLp 2 (unitDirection g)) := by
    rw [hμ, ← gam_toLp, Measure.map_map measurable_U (by fun_prop)]
    congr 1
    funext g
    exact (toLp_unit g).symm
  have hs : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      (WithLp.toLp 2 (secondDirection p.1 p.2) : E n)) :=
    (WithLp.measurable_toLp 2 _).comp measurable_secondDirection
  have νe : ν = ((gam n).prod (gam n)).map
      (fun p => WithLp.toLp 2 (secondDirection p.1 p.2)) := by
    rw [hν, ← gam_toLp_prod, Measure.map_map measurable_R (by fun_prop)]
    congr 1
    funext p
    exact (toLp_second p.1 p.2).symm
  have huniq : ν = μ := by
    refine sphere_unique ν μ (fun O => ?_) (fun O => ?_) ?_ ?_
    · have hO : Measurable O := O.continuous.measurable
      have hOO : Measurable (Prod.map O O) := hO.prodMap hO
      have h1 : ((stdGaussian (E n)).prod (stdGaussian (E n))).map (Prod.map O O)
          = (stdGaussian (E n)).prod (stdGaussian (E n)) := by
        rw [← Measure.map_prod_map _ _ hO hO, stdGaussian_map O]
      rw [hν, Measure.map_map hO measurable_R]
      conv_rhs => rw [← h1, Measure.map_map measurable_R hOO]
      congr 1
      funext p
      exact (R_map O p.1 p.2).symm
    · have hO : Measurable O := O.continuous.measurable
      rw [hμ, Measure.map_map hO measurable_U]
      conv_rhs => rw [← stdGaussian_map O, Measure.map_map measurable_U hO]
      congr 1
      funext x
      exact (U_map O x).symm
    · rw [νe, ae_map_iff hs.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
      have hm : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) |
          ‖(WithLp.toLp 2 (secondDirection p.1 p.2) : E n)‖ = 1} :=
        measurableSet_eq_fun hs.norm measurable_const
      refine (Measure.ae_prod_iff_ae_ae hm).mpr ?_
      filter_upwards [ae_orthonormal hn] with g hg
      filter_upwards [hg] with h hh
      exact norm_eq_one_of_dot _ hh.2.1
    · have hu : Measurable (fun g : Fin n → ℝ => (WithLp.toLp 2 (unitDirection g) : E n)) :=
        (WithLp.measurable_toLp 2 _).comp measurable_unitDirection
      rw [μe, ae_map_iff hu.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
      filter_upwards [ae_ne_zero (n := n) (by omega)] with g hg
      exact norm_eq_one_of_dot _ (dot_self_unit g hg)
  have hG : Measurable (fun x : E n => F (WithLp.ofLp x)) := hF.comp (WithLp.measurable_ofLp 2 _)
  have hu : Measurable (fun g : Fin n → ℝ => (WithLp.toLp 2 (unitDirection g) : E n)) :=
    (WithLp.measurable_toLp 2 _).comp measurable_unitDirection
  have a : ∫⁻ x, F (WithLp.ofLp x) ∂ν
      = ∫⁻ p, F (secondDirection p.1 p.2) ∂(gam n).prod (gam n) := by
    rw [νe, lintegral_map hG hs]
  have b : ∫⁻ x, F (WithLp.ofLp x) ∂μ = ∫⁻ g, F (unitDirection g) ∂gam n := by
    rw [μe, lintegral_map hG hu]
  rw [← a, ← b, huniq]

/-! ### The no-prior -/

lemma frob_outer (u v : Fin n → ℝ) : frobeniusInner (outer u) (outer v) = dot u v ^ 2 := by
  unfold frobeniusInner outer dot
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

noncomputable def pairT (q : (Fin n → ℝ) × (Fin n → ℝ)) : Mat n n :=
  (Real.sqrt 2)⁻¹ • (outer q.1 + outer q.2)

lemma frob_pair (p q : (Fin n → ℝ) × (Fin n → ℝ)) :
    frobeniusInner (pairT p) (pairT q)
      = (dot p.1 q.1 ^ 2 + dot p.2 q.1 ^ 2 + (dot p.1 q.2 ^ 2 + dot p.2 q.2 ^ 2)) / 2 := by
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have e : frobeniusInner (pairT p) (pairT q)
      = (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ *
        (frobeniusInner (outer p.1) (outer q.1) + frobeniusInner (outer p.2) (outer q.1)
          + (frobeniusInner (outer p.1) (outer q.2) + frobeniusInner (outer p.2) (outer q.2))) := by
    unfold frobeniusInner pairT
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [e, hs]
  simp only [frob_outer]
  ring

def Frame (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {q | dot q.1 q.1 = 1 ∧ dot q.2 q.2 = 1 ∧ dot q.1 q.2 = 0}

lemma isCompact_Frame : IsCompact (Frame n) := by
  have d : ∀ f g : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ), Continuous f → Continuous g →
      Continuous (fun q => dot (f q) (g q)) := by
    intro f g hf hg
    unfold dot; fun_prop
  have hc : IsClosed (Frame n) :=
    (isClosed_eq (d _ _ continuous_fst continuous_fst) continuous_const).inter
      ((isClosed_eq (d _ _ continuous_snd continuous_snd) continuous_const).inter
        (isClosed_eq (d _ _ continuous_fst continuous_snd) continuous_const))
  have hbox : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (-1:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine (hbox.prod hbox).of_isClosed_subset hc fun q hq => ?_
  have b : ∀ u : Fin n → ℝ, dot u u = 1 → u ∈ Set.univ.pi fun _ : Fin n => Set.Icc (-1:ℝ) 1 := by
    intro u hu i _
    have h1 : u i * u i ≤ 1 := by
      have h := Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
      exact h.trans (le_of_eq hu)
    constructor <;> nlinarith
  exact ⟨b _ hq.1, b _ hq.2.1⟩

lemma continuous_pairT : Continuous (pairT (n := n)) := by
  refine continuous_matrix fun i j => ?_
  show Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
    (Real.sqrt 2)⁻¹ * (q.1 i * q.1 j + q.2 i * q.2 j))
  fun_prop

def K (n : ℕ) : Set (Mat n n) := pairT '' Frame n

lemma isClosed_K : IsClosed (K n) := (isCompact_Frame.image continuous_pairT).isClosed

noncomputable def frameOf (p : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (unitDirection p.1, secondDirection p.1 p.2)

lemma noTarget_eq (p : (Fin n → ℝ) × (Fin n → ℝ)) : noTarget p = pairT (frameOf p) := rfl

lemma measurable_frameOf : Measurable (frameOf (n := n)) :=
  (measurable_unitDirection.comp measurable_fst).prodMk measurable_secondDirection

lemma measurable_noT : Measurable (noTarget (n := n)) :=
  continuous_pairT.measurable.comp measurable_frameOf

instance noPrior_prob (n : ℕ) : IsProbabilityMeasure (noPrior n) := by
  unfold noPrior
  rw [coordinateLaw_eq]
  exact Measure.isProbabilityMeasure_map measurable_noT.aemeasurable

lemma ae_frame (hn : 2 ≤ n) : ∀ᵐ p ∂(gam n).prod (gam n), frameOf p ∈ Frame n := by
  have hm : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | frameOf p ∈ Frame n} :=
    measurable_frameOf isCompact_Frame.isClosed.measurableSet
  refine (Measure.ae_prod_iff_ae_ae hm).mpr ?_
  filter_upwards [ae_orthonormal hn] with g hg
  filter_upwards [hg] with h hh
  exact hh

lemma ae_mem_K (hn : 2 ≤ n) : ∀ᵐ A ∂noPrior n, A ∈ K n := by
  have hm : MeasurableSet (K n) := isClosed_K.measurableSet
  unfold noPrior
  rw [coordinateLaw_eq, ae_map_iff measurable_noT.aemeasurable (by exact hm)]
  filter_upwards [ae_frame hn] with p hp
  exact ⟨frameOf p, hp, rfl⟩

/-- Bessel's inequality for an orthonormal pair. -/
lemma bessel (u1 u2 v : Fin n → ℝ) (h1 : dot u1 u1 = 1) (h2 : dot u2 u2 = 1) (h12 : dot u1 u2 = 0)
    (hv : dot v v = 1) : dot u1 v ^ 2 + dot u2 v ^ 2 ≤ 1 := by
  set a := dot u1 v with ha
  set b := dot u2 v with hb
  have h0 : 0 ≤ ∑ i, (v i - a * u1 i - b * u2 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : ∑ i, (v i - a * u1 i - b * u2 i) ^ 2
      = dot v v + a ^ 2 * dot u1 u1 + b ^ 2 * dot u2 u2 - 2 * a * dot u1 v - 2 * b * dot u2 v
        + 2 * a * b * dot u1 u2 := by
    unfold dot
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, hv, h1, h2, h12, ← ha, ← hb] at h0
  nlinarith

lemma K_self {A : Mat n n} (hA : A ∈ K n) : frobeniusInner A A = 1 := by
  obtain ⟨q, ⟨h1, h2, h12⟩, rfl⟩ := hA
  have h21 : dot q.2 q.1 = 0 := by
    rw [← h12]; unfold dot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [frob_pair, h1, h2, h12, h21]; norm_num

lemma K_pair {A B : Mat n n} (hA : A ∈ K n) (hB : B ∈ K n) :
    0 ≤ frobeniusInner A B ∧ frobeniusInner A B ≤ 1 := by
  obtain ⟨p, ⟨h1, h2, h12⟩, rfl⟩ := hA
  obtain ⟨q, ⟨k1, k2, -⟩, rfl⟩ := hB
  rw [frob_pair]
  refine ⟨by positivity, ?_⟩
  have b1 := bessel p.1 p.2 q.1 h1 h2 h12 k1
  have b2 := bessel p.1 p.2 q.2 h1 h2 h12 k2
  linarith

/-- Convexity of `x ↦ x⁻ᵀ`. -/
lemma inv_pow_mid (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (T : ℕ) :
    (ENNReal.ofReal ((x + y) / 2))⁻¹ ^ T
      ≤ 2⁻¹ * (ENNReal.ofReal x)⁻¹ ^ T + 2⁻¹ * (ENNReal.ofReal y)⁻¹ ^ T := by
  have half : (2:ℝ≥0∞)⁻¹ * 1 + 2⁻¹ * 1 = 1 := by
    rw [mul_one, ENNReal.inv_two_add_inv_two]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [pow_zero, half, le_refl]
  have top : (2:ℝ≥0∞)⁻¹ * ⊤ = ⊤ := ENNReal.mul_top (by simp)
  rcases hx.lt_or_eq with hx0 | hx0
  swap
  · rw [← hx0, ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.top_pow hT.ne', top, top_add]
    exact le_top
  rcases hy.lt_or_eq with hy0 | hy0
  swap
  · rw [← hy0, ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.top_pow hT.ne', top, add_top]
    exact le_top
  have hm : 0 < (x + y) / 2 := by positivity
  have key : ((x + y) / 2)⁻¹ ^ T ≤ 2⁻¹ * x⁻¹ ^ T + 2⁻¹ * y⁻¹ ^ T := by
    have h1 : ((x + y) / 2)⁻¹ ≤ (x⁻¹ + y⁻¹) / 2 := by
      have e : (x⁻¹ + y⁻¹) / 2 = (x + y) / (2 * x * y) := by field_simp; ring
      rw [e, inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (x - y)]
    have h2 := add_pow_le (inv_nonneg.mpr hx) (inv_nonneg.mpr hy) T
    have h3 : ((x⁻¹ + y⁻¹) / 2) ^ T ≤ 2⁻¹ * x⁻¹ ^ T + 2⁻¹ * y⁻¹ ^ T := by
      obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
      rw [div_pow, div_le_iff₀ (by positivity)]
      refine h2.trans (le_of_eq ?_)
      rw [Nat.add_sub_cancel, pow_succ (2:ℝ) k]
      ring
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hm.le) h1 T).trans h3
  have conv : ∀ z : ℝ, 0 < z → (ENNReal.ofReal z)⁻¹ ^ T = ENNReal.ofReal (z⁻¹ ^ T) := by
    intro z hz
    rw [← ENNReal.ofReal_inv_of_pos hz, ← ENNReal.ofReal_pow (inv_nonneg.mpr hz.le)]
  have h2 : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [conv _ hm, conv _ hx0, conv _ hy0, h2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

noncomputable def F {n : ℕ} (T : ℕ) (A B : Mat n n) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - frobeniusInner A B))⁻¹ ^ T

lemma measurable_F {n : ℕ} (T : ℕ) : Measurable (Function.uncurry (F (n := n) T)) :=
  (((measurable_const.sub (measurable_frob measurable_fst measurable_snd)).ennreal_ofReal).inv).pow_const T

lemma measurable_F_right {n : ℕ} (T : ℕ) (A : Mat n n) : Measurable (F T A) := by
  show Measurable (fun B => (ENNReal.ofReal (1 - frobeniusInner A B))⁻¹ ^ T)
  exact (((measurable_const.sub (measurable_frob measurable_const measurable_id)).ennreal_ofReal).inv).pow_const T

attribute [local irreducible] F frobeniusInner unitDirection secondDirection noTarget pairT
  gaussianReal dot sphF

lemma moment (m T : ℕ) (h : 2 * T < m) :
    ∫⁻ A, ∫⁻ B, F T A B ∂noPrior (m+2) ∂noPrior (m+2)
      ≤ ENNReal.ofReal (m / (m - 2 * T)) := by
  have hFm : Measurable (Function.uncurry (F (n := m+2) T)) := measurable_F T
  have hFA : ∀ A : Mat (m+2) (m+2), Measurable (F T A) := fun A => measurable_F_right T A
  have houter : Measurable (fun A => ∫⁻ B, F T A B ∂noPrior (m+2)) := hFm.lintegral_prod_right'
  have hnp : noPrior (m+2) = ((gam (m+2)).prod (gam (m+2))).map noTarget := rfl
  have e : ∫⁻ A, ∫⁻ B, F T A B ∂noPrior (m+2) ∂noPrior (m+2)
      = ∫⁻ p, ∫⁻ q, F T (noTarget p) (noTarget q) ∂((gam (m+2)).prod (gam (m+2))) ∂((gam (m+2)).prod (gam (m+2))) := by
    conv_lhs => arg 1; rw [hnp]
    rw [lintegral_map houter measurable_noT]
    refine lintegral_congr fun p => ?_
    rw [hnp, lintegral_map (hFA _) measurable_noT]
  rw [e]
  have key : ∀ᵐ p ∂((gam (m+2)).prod (gam (m+2))), ∫⁻ q, F T (noTarget p) (noTarget q) ∂((gam (m+2)).prod (gam (m+2))) ≤ ENNReal.ofReal (m / (m - 2 * T)) := by
    filter_upwards [ae_frame (n := m+2) (by omega)] with p hp
    obtain ⟨h1, h2, h12⟩ := hp
    obtain ⟨u1, hu1⟩ : ∃ u, u = (frameOf p).1 := ⟨_, rfl⟩
    obtain ⟨u2, hu2⟩ : ∃ u, u = (frameOf p).2 := ⟨_, rfl⟩
    rw [← hu1] at h1 h12
    rw [← hu2] at h2 h12
    obtain ⟨S, hS⟩ : ∃ S, S = sphF T u1 u2 := ⟨_, rfl⟩
    have hSm : Measurable S := by
      rw [hS]; unfold sphF dot; fun_prop
    have hpt : ∀ᵐ q ∂((gam (m+2)).prod (gam (m+2))), F T (noTarget p) (noTarget q)
        ≤ 2⁻¹ * S (unitDirection q.1) + 2⁻¹ * S (secondDirection q.1 q.2) := by
      filter_upwards [ae_frame (n := m+2) (by omega)] with q hq
      obtain ⟨k1, k2, -⟩ := hq
      have b1 := bessel u1 u2 (frameOf q).1 h1 h2 h12 k1
      have b2 := bessel u1 u2 (frameOf q).2 h1 h2 h12 k2
      have hc : 1 - frobeniusInner (noTarget p) (noTarget q)
          = ((1 - dot u1 (frameOf q).1 ^ 2 - dot u2 (frameOf q).1 ^ 2)
            + (1 - dot u1 (frameOf q).2 ^ 2 - dot u2 (frameOf q).2 ^ 2)) / 2 := by
        rw [noTarget_eq, noTarget_eq, frob_pair, ← hu1, ← hu2]; ring

      unfold F
      rw [hc]
      rw [hS]; unfold sphF
      exact inv_pow_mid _ _ (by linarith) (by linarith) T
    have m1 : Measurable (fun q : (Fin (m+2) → ℝ) × (Fin (m+2) → ℝ) =>
        2⁻¹ * S (unitDirection q.1)) :=
      (hSm.comp (measurable_unitDirection.comp measurable_fst)).const_mul _
    have I1 : ∫⁻ q, S (unitDirection q.1) ∂((gam (m+2)).prod (gam (m+2))) = ENNReal.ofReal (m / (m - 2 * T)) := by
      have hm : Measurable (fun q : (Fin (m+2) → ℝ) × (Fin (m+2) → ℝ) => S (unitDirection q.1)) :=
        hSm.comp (measurable_unitDirection.comp measurable_fst)
      rw [lintegral_prod _ hm.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      rw [hS]; exact sphere_integral m T h u1 u2 h1 h2 h12
    have I2 : ∫⁻ q, S (secondDirection q.1 q.2) ∂((gam (m+2)).prod (gam (m+2))) = ENNReal.ofReal (m / (m - 2 * T)) := by
      rw [second_uniform (by omega) S hSm]
      rw [hS]; exact sphere_integral m T h u1 u2 h1 h2 h12
    have m3 : Measurable (fun q : (Fin (m+2) → ℝ) × (Fin (m+2) → ℝ) =>
        S (unitDirection q.1)) := hSm.comp (measurable_unitDirection.comp measurable_fst)
    have m2 : Measurable (fun q : (Fin (m+2) → ℝ) × (Fin (m+2) → ℝ) =>
        S (secondDirection q.1 q.2)) := hSm.comp measurable_secondDirection
    refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
    rw [lintegral_add_left m1, lintegral_const_mul _ m3, lintegral_const_mul _ m2, I1, I2,
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  refine (lintegral_mono_ae key).trans (le_of_eq ?_)
  have : IsProbabilityMeasure ((gam (m+2)).prod (gam (m+2))) := by infer_instance
  simp

end MatrixSenseRank.Testing.Supplement.Dev.L9

namespace MatrixSenseRank.Testing.Supplement

theorem chk_lemma_9 :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ n T : ℕ, 2 ≤ n → 1 ≤ T → (T : ℝ) ≤ c₀ * n →
        chiSquared (priorSamples (noPrior n) T) (nullSamples n T) ≤
          ENNReal.ofReal (C * T / n) := by
  refine ⟨1 / 100, 4, by norm_num, by norm_num, fun n T hn hT1 hT => ?_⟩
  obtain ⟨m, rfl, h2T, hle, hge⟩ := Dev.LB.numeric n T hT1 hT
  have hK := Dev.L9.ae_mem_K (n := m+2) (by omega)
  have h := Dev.LB.chi_le (T := T) (noPrior (m+2)) (1 + 4 * T / ((m+2 : ℕ) : ℝ))
    (le_trans hge hle)
    (by filter_upwards [hK] with A hA using Dev.L9.K_self hA)
    (by
      filter_upwards [hK] with A hA
      filter_upwards [hK] with B hB using Dev.L9.K_pair hA hB)
    ((Dev.L9.moment m T h2T).trans (ENNReal.ofReal_le_ofReal hle))
  rwa [add_sub_cancel_left] at h

end MatrixSenseRank.Testing.Supplement

end

theorem solution : type_of% @MatrixSenseRank.Testing.Supplement.chk_lemma_9 := @MatrixSenseRank.Testing.Supplement.chk_lemma_9
