-- Prove2me | solution 1 for AvramDividend.Classical.verification_C2_halfline
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:14.79541+00:00
-- url     : https://prove2.me/submissions/006d218d-8bf8-4025-8b75-bb9e2648e0f1

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_dc.hex_93.Thm_AvramDividend_Classical_dividendValue_le_of_uniform_truncated_bounds

section
open MeasureTheory Set
open scoped NNReal ENNReal

namespace AD3
open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

noncomputable def expSum {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), a k * Real.exp ((k : ℕ) * y)

noncomputable def expSumL (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) {N : ℕ}
    (a : Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), a k * (X.ψ ((k : ℕ) : ℝ) - q) * Real.exp ((k : ℕ) * y)

noncomputable def linExt (g : ℝ → ℝ) (M s : ℝ) (y : ℝ) : ℝ :=
  if y ≤ M then g y else g M + s * (y - M)

def GoodW (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (w : ℝ → ℝ) (C : ℝ) : Prop :=
  ContinuousOn w (Ici 0) ∧ w 0 = 0 ∧ (∀ y < 0, w y = 0) ∧ ContDiffOn ℝ 2 w (Ioi 0) ∧
    (∀ y : ℝ, 0 < y → 1 ≤ deriv w y) ∧
    (∀ y : ℝ, 0 < y → y < C → X.generator w y - q * w y ≤ 0)

end AD3

namespace AD3

theorem expSum_contDiff {N : ℕ} (a : Fin (N + 1) → ℝ) : ContDiff ℝ 2 (expSum a) := by
  unfold expSum
  apply ContDiff.sum
  intro k _
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

end AD3
end


section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AD3
open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

private lemma ge_nu_Iic_lt_top (X : SpectrallyNegativeLevy P 𝓕) : X.ν (Iic (-1 : ℝ)) < ⊤ := by
  have hle : ENNReal.ofReal (min 1 ((1:ℝ) ^ 2)) * X.ν (Iic (-1)) ≤
      ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂X.ν := by
    calc ENNReal.ofReal (min 1 ((1:ℝ) ^ 2)) * X.ν (Iic (-1))
        = ∫⁻ _ in Iic (-1:ℝ), ENNReal.ofReal (min 1 ((1:ℝ) ^ 2)) ∂X.ν := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Iic (-1:ℝ), ENNReal.ofReal (min 1 (y ^ 2)) ∂X.ν := by
            apply setLIntegral_mono' measurableSet_Iic
            intro y hy
            apply ENNReal.ofReal_le_ofReal
            apply min_le_min_left
            have h1 : 1 ≤ -y := by linarith [Set.mem_Iic.mp hy]
            nlinarith
      _ ≤ ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂X.ν := setLIntegral_le_lintegral _ _
  have h1 : ENNReal.ofReal (min 1 ((1:ℝ) ^ 2)) = 1 := by norm_num
  rw [h1, one_mul] at hle
  exact lt_of_le_of_lt hle X.ν_integrable

private lemma ge_sq_integrableOn (X : SpectrallyNegativeLevy P 𝓕) :
    IntegrableOn (fun z : ℝ => z ^ 2) (Ioo (-1 : ℝ) 0) X.ν := by
  refine ⟨(continuous_pow 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ z in Ioo (-1:ℝ) 0, ‖z ^ 2‖ₑ ∂X.ν
        = ∫⁻ z in Ioo (-1:ℝ) 0, ENNReal.ofReal (min 1 (z ^ 2)) ∂X.ν := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro z hz
        have h1 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
        dsimp only
        rw [min_eq_right h1, Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg z)]
    _ ≤ ∫⁻ z, ENNReal.ofReal (min 1 (z ^ 2)) ∂X.ν := setLIntegral_le_lintegral _ _
    _ < ⊤ := X.ν_integrable

private lemma ge_integrand_measurable {f : ℝ → ℝ} (hf : Continuous f) (y : ℝ) :
    Measurable (SpectrallyNegativeLevy.generatorIntegrand f y) := by
  unfold SpectrallyNegativeLevy.generatorIntegrand
  refine ((hf.comp (continuous_const.add continuous_id)).measurable.sub measurable_const).sub ?_
  exact (measurable_const.mul measurable_id).mul (measurable_one.indicator measurableSet_Ioo)

private lemma ge_split_bound (X : SpectrallyNegativeLevy P 𝓕) {F : ℝ → ℝ} (hF : Measurable F)
    {A B : ℝ}
    (h1 : ∀ z ∈ Ioo (-1:ℝ) 0, |F z| ≤ A * z ^ 2) (h2 : ∀ z ≤ -1, |F z| ≤ B) :
    IntegrableOn F (Iio 0) X.ν ∧
      |∫ z in Iio 0, F z ∂X.ν| ≤
        A * (∫ z in Ioo (-1:ℝ) 0, z ^ 2 ∂X.ν) + B * (X.ν (Iic (-1))).toReal := by
  have hsplit : Iio (0 : ℝ) = Iic (-1 : ℝ) ∪ Ioo (-1 : ℝ) 0 := by
    ext y; simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]; constructor
    · intro hy; by_cases h : y ≤ -1
      · exact Or.inl h
      · exact Or.inr ⟨by linarith, hy⟩
    · rintro (h | ⟨_, h⟩) <;> linarith
  have hfin := ge_nu_Iic_lt_top X
  have : IsFiniteMeasure (X.ν.restrict (Iic (-1 : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hb2 : ∀ᵐ z ∂(X.ν.restrict (Iic (-1 : ℝ))), ‖F z‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
    rw [Real.norm_eq_abs]; exact h2 z hz
  have hI1 : IntegrableOn F (Iic (-1)) X.ν :=
    (integrable_const B).mono' hF.aestronglyMeasurable hb2
  have hsq := ge_sq_integrableOn X
  have hb1 : ∀ᵐ z ∂(X.ν.restrict (Ioo (-1 : ℝ) 0)), ‖F z‖ ≤ A * z ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_eq_abs]; exact h1 z hz
  have hI2 : IntegrableOn F (Ioo (-1) 0) X.ν :=
    (hsq.const_mul A).mono' hF.aestronglyMeasurable hb1
  refine ⟨hsplit ▸ hI1.union hI2, ?_⟩
  have hdisj : Disjoint (Iic (-1 : ℝ)) (Ioo (-1 : ℝ) 0) :=
    Set.disjoint_left.mpr fun z h1 h2 => by
      linarith [Set.mem_Iic.mp h1, (Set.mem_Ioo.mp h2).1]
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioo hI1 hI2]
  have e1 : |∫ z in Iic (-1:ℝ), F z ∂X.ν| ≤ B * (X.ν (Iic (-1))).toReal := by
    have := norm_integral_le_of_norm_le (integrable_const B) hb2
    rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul, measureReal_def] at this
    linarith
  have e2 : |∫ z in Ioo (-1:ℝ) 0, F z ∂X.ν| ≤ A * ∫ z in Ioo (-1:ℝ) 0, z ^ 2 ∂X.ν := by
    have := norm_integral_le_of_norm_le (hsq.const_mul A) hb1
    rwa [Real.norm_eq_abs, integral_const_mul] at this
  calc _ ≤ |∫ z in Iic (-1:ℝ), F z ∂X.ν| + |∫ z in Ioo (-1:ℝ) 0, F z ∂X.ν| := abs_add_le _ _
    _ ≤ _ := by linarith

private lemma ge_perturb_core (X : SpectrallyNegativeLevy P 𝓕) (Δ : ℝ → ℝ) (η y : ℝ)
    (hΔ : ContDiff ℝ 2 Δ) (hη : 0 ≤ η)
    (hb : ∀ z ≤ y, |Δ z| ≤ η ∧ |deriv Δ z| ≤ η ∧ |iteratedDeriv 2 Δ z| ≤ η) :
    X.GeneratorIntegrable Δ y ∧
      |∫ z in Iio 0, SpectrallyNegativeLevy.generatorIntegrand Δ y z ∂X.ν| ≤
        η * (∫ z in Ioo (-1:ℝ) 0, z ^ 2 ∂X.ν) + (2 * η) * (X.ν (Iic (-1))).toReal := by
  have hd1 : Differentiable ℝ Δ := hΔ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv Δ) := by
    have := hΔ.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at this
  have hdd : ∀ z, deriv (deriv Δ) z = iteratedDeriv 2 Δ z := by
    intro z; rw [iteratedDeriv_succ, iteratedDeriv_one]
  apply ge_split_bound X (ge_integrand_measurable hd1.continuous y)
  · intro z hz
    have key := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := fun t => Δ (y + t) - deriv Δ y * t) (s := Icc z 0) (C := η * |z|) (x := z) (y := 0)
        ?_ ?_ (convex_Icc z 0) ⟨le_rfl, hz.2.le⟩ ⟨hz.2.le, le_rfl⟩
    rotate_left
    · intro t _
      exact ((hd1 (y + t)).comp t ((differentiableAt_const _).add differentiableAt_id)).sub
        ((differentiableAt_const _).mul differentiableAt_id)
    · intro t ht
      have hderiv : deriv (fun t => Δ (y + t) - deriv Δ y * t) t = deriv Δ (y + t) - deriv Δ y := by
        have h : HasDerivAt (fun t => Δ (y + t) - deriv Δ y * t)
            (deriv Δ (y + t) - deriv Δ y * 1) t :=
          ((hd1 (y + t)).hasDerivAt.comp_const_add y t).sub
            ((hasDerivAt_id t).const_mul (deriv Δ y))
        rw [h.deriv, mul_one]
      rw [hderiv]
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv Δ) (s := Iic y) (C := η)
        (fun u _ => hd2 u)
        (fun u hu => by rw [hdd, Real.norm_eq_abs]; exact (hb u hu).2.2) (convex_Iic y)
        (x := y) (y := y + t) (by simp) (by simp only [mem_Iic]; linarith [ht.2])
      calc ‖deriv Δ (y + t) - deriv Δ y‖ ≤ η * ‖y + t - y‖ := hm
        _ ≤ η * |z| := by
          apply mul_le_mul_of_nonneg_left _ hη
          rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonpos ht.2,
            abs_of_neg hz.2]
          linarith [ht.1]
    have hind : (Ioo (-1:ℝ) 1).indicator (1 : ℝ → ℝ) z = 1 := by
      rw [indicator_of_mem (show z ∈ Ioo (-1:ℝ) 1 from ⟨hz.1, by linarith [hz.2]⟩)]; rfl
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [hind]
    simp only [add_zero, mul_zero, sub_zero, zero_sub, Real.norm_eq_abs, abs_neg] at key
    rw [show Δ (y + z) - Δ y - deriv Δ y * z * 1 = -(Δ y - (Δ (y + z) - deriv Δ y * z)) by ring,
      abs_neg]
    calc _ ≤ η * |z| * |z| := key
      _ = η * z ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring
  · intro z hz
    have hind : (Ioo (-1:ℝ) 1).indicator (1 : ℝ → ℝ) z = 0 :=
      indicator_of_notMem (fun h => by linarith [h.1]) _
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [hind, mul_zero, sub_zero]
    have h1 := (hb (y + z) (by linarith)).1
    have h2 := (hb y le_rfl).1
    calc |Δ (y + z) - Δ y| ≤ |Δ (y + z)| + |Δ y| := abs_sub _ _
      _ ≤ 2 * η := by linarith

private lemma ge_hasDerivAt_exp (k : ℕ) (z : ℝ) :
    HasDerivAt (fun z => Real.exp ((k : ℝ) * z)) ((k : ℝ) * Real.exp ((k : ℝ) * z)) z := by
  have h1 : HasDerivAt (fun z : ℝ => (k : ℝ) * z) (k : ℝ) z := by
    simpa using (hasDerivAt_id z).const_mul (k : ℝ)
  have := h1.exp
  convert this using 1; ring

private lemma ge_deriv_exp (k : ℕ) :
    deriv (fun z => Real.exp ((k : ℝ) * z)) = fun z => (k : ℝ) * Real.exp ((k : ℝ) * z) :=
  funext fun z => (ge_hasDerivAt_exp k z).deriv

private lemma ge_deriv2_exp (k : ℕ) (z : ℝ) :
    iteratedDeriv 2 (fun z => Real.exp ((k : ℝ) * z)) z =
      (k : ℝ) ^ 2 * Real.exp ((k : ℝ) * z) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, ge_deriv_exp, ((ge_hasDerivAt_exp k z).const_mul (k : ℝ)).deriv]
  ring

theorem gen_exp (X : SpectrallyNegativeLevy P 𝓕) (k : ℕ) (y : ℝ) :
    X.GeneratorIntegrable (fun z => Real.exp ((k : ℝ) * z)) y ∧
      X.generator (fun z => Real.exp ((k : ℝ) * z)) y = X.ψ (k : ℝ) * Real.exp ((k : ℝ) * y) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (k : ℝ) ≤ 1 + (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
  have hey := Real.exp_pos ((k : ℝ) * y)
  have hcd : ContDiff ℝ 2 (fun z => Real.exp ((k : ℝ) * z)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  refine ⟨(ge_perturb_core X _ ((1 + (k : ℝ) ^ 2) * Real.exp ((k : ℝ) * y)) y hcd
    (by positivity) ?_).1, ?_⟩
  · intro z hz
    have he : Real.exp ((k : ℝ) * z) ≤ Real.exp ((k : ℝ) * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hk0)
    have hez := Real.exp_pos ((k : ℝ) * z)
    rw [ge_deriv_exp, ge_deriv2_exp]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos hez]; nlinarith [sq_nonneg (k : ℝ)]
    · rw [abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left he hk0, mul_nonneg (sub_nonneg.mpr hk1) hey.le]
    · rw [abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (k : ℝ))]
  · have hint : (fun z => SpectrallyNegativeLevy.generatorIntegrand
        (fun z => Real.exp ((k : ℝ) * z)) y z) = fun z => Real.exp ((k : ℝ) * y) *
          (Real.exp ((k : ℝ) * z) - 1 - (k : ℝ) * z * (Ioo (-1 : ℝ) 1).indicator 1 z) := by
      funext z
      unfold SpectrallyNegativeLevy.generatorIntegrand
      rw [ge_deriv_exp]
      dsimp only
      rw [mul_add, Real.exp_add]
      ring
    unfold SpectrallyNegativeLevy.generator SpectrallyNegativeLevy.ψ laplaceExponent
    rw [ge_deriv2_exp, ge_deriv_exp, hint, integral_const_mul]
    ring

theorem gen_expSum (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ)
    (y : ℝ) :
    X.GeneratorIntegrable (expSum a) y ∧
      X.generator (expSum a) y - q * expSum a y = expSumL X q a y := by
  set e : Fin (N + 1) → ℝ → ℝ := fun k z => Real.exp (((k : ℕ) : ℝ) * z) with he
  have hexp : expSum a = fun z => ∑ k, a k * e k z := rfl
  have hD : ∀ z, HasDerivAt (expSum a) (∑ k, a k * (((k : ℕ) : ℝ) * e k z)) z := by
    intro z
    have h1 : HasDerivAt (∑ k ∈ Finset.univ, fun z => a k * e k z)
        (∑ k ∈ Finset.univ, a k * (((k : ℕ) : ℝ) * e k z)) z :=
      HasDerivAt.sum (fun k _ => (ge_hasDerivAt_exp (k : ℕ) z).const_mul (a k))
    rw [hexp]
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by
      rw [Finset.sum_apply])
  have hDf : deriv (expSum a) = fun z => ∑ k, (a k * ((k : ℕ) : ℝ)) * e k z := by
    funext z; rw [(hD z).deriv]; apply Finset.sum_congr rfl; intro k _; ring
  have hD2 : iteratedDeriv 2 (expSum a) y = ∑ k, a k * (((k : ℕ) : ℝ) ^ 2 * e k y) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hDf]
    have h1 : HasDerivAt (∑ k ∈ Finset.univ, fun z => (a k * ((k : ℕ) : ℝ)) * e k z)
        (∑ k ∈ Finset.univ, (a k * ((k : ℕ) : ℝ)) * (((k : ℕ) : ℝ) * e k y)) y :=
      HasDerivAt.sum (fun k _ => (ge_hasDerivAt_exp (k : ℕ) y).const_mul (a k * ((k : ℕ) : ℝ)))
    rw [(h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by
      rw [Finset.sum_apply])).deriv]
    apply Finset.sum_congr rfl; intro k _; ring
  have hI : ∀ z, SpectrallyNegativeLevy.generatorIntegrand (expSum a) y z =
      ∑ k, a k * SpectrallyNegativeLevy.generatorIntegrand (e k) y z := by
    intro z
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [hDf, he]
    simp only [ge_deriv_exp, hexp, he, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hInt : ∀ k, IntegrableOn (SpectrallyNegativeLevy.generatorIntegrand (e k) y) (Iio 0) X.ν :=
    fun k => (gen_exp X (k : ℕ) y).1
  have hval : ∀ k, ∫ z in Iio 0, SpectrallyNegativeLevy.generatorIntegrand (e k) y z ∂X.ν =
      X.ψ ((k : ℕ) : ℝ) * e k y - X.σ ^ 2 / 2 * (((k : ℕ) : ℝ) ^ 2 * e k y) -
        X.c * (((k : ℕ) : ℝ) * e k y) := by
    intro k
    have h := (gen_exp X (k : ℕ) y).2
    unfold SpectrallyNegativeLevy.generator at h
    rw [ge_deriv2_exp, ge_deriv_exp] at h
    simp only [he]
    linarith
  have hsumI : IntegrableOn (fun z => ∑ k, a k * SpectrallyNegativeLevy.generatorIntegrand (e k) y z)
      (Iio 0) X.ν := integrable_finsetSum _ (fun k _ => (hInt k).const_mul (a k))
  have hIfun : SpectrallyNegativeLevy.generatorIntegrand (expSum a) y =
      fun z => ∑ k, a k * SpectrallyNegativeLevy.generatorIntegrand (e k) y z := funext hI
  refine ⟨by unfold SpectrallyNegativeLevy.GeneratorIntegrable; rw [hIfun]; exact hsumI, ?_⟩
  unfold SpectrallyNegativeLevy.generator expSumL
  rw [hD2, hDf, hIfun, integral_finsetSum _ (fun k _ => (hInt k).const_mul (a k))]
  simp only [integral_const_mul, hval, hexp]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _
  simp only [he]
  ring

theorem gen_sub (X : SpectrallyNegativeLevy P 𝓕) (f g : ℝ → ℝ) (y : ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfi : X.GeneratorIntegrable f y) (hgi : X.GeneratorIntegrable g y) :
    X.GeneratorIntegrable (f - g) y ∧ X.generator (f - g) y = X.generator f y - X.generator g y := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := by
    have := hf.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at this
  have hg2 : Differentiable ℝ (deriv g) := by
    have := hg.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at this
  have hD : deriv (f - g) = deriv f - deriv g := by
    funext z
    exact ((hf1 z).hasDerivAt.sub (hg1 z).hasDerivAt).deriv
  have hD2 : iteratedDeriv 2 (f - g) y = iteratedDeriv 2 f y - iteratedDeriv 2 g y := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hD]
    exact ((hf2 y).hasDerivAt.sub (hg2 y).hasDerivAt).deriv
  have hI : SpectrallyNegativeLevy.generatorIntegrand (f - g) y =
      fun z => SpectrallyNegativeLevy.generatorIntegrand f y z -
        SpectrallyNegativeLevy.generatorIntegrand g y z := by
    funext z
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [hD]
    simp only [Pi.sub_apply]
    ring
  refine ⟨by unfold SpectrallyNegativeLevy.GeneratorIntegrable; rw [hI]; exact hfi.sub hgi, ?_⟩
  unfold SpectrallyNegativeLevy.generator
  rw [hD2, hD, hI, integral_sub hfi hgi]
  simp only [Pi.sub_apply]
  ring

theorem gen_perturb (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Δ : ℝ → ℝ) (η y : ℝ), ContDiff ℝ 2 Δ → 0 ≤ η →
      (∀ z ≤ y, |Δ z| ≤ η ∧ |deriv Δ z| ≤ η ∧ |iteratedDeriv 2 Δ z| ≤ η) →
      X.GeneratorIntegrable Δ y ∧ |X.generator Δ y| ≤ K * η := by
  set I2 := ∫ z in Ioo (-1:ℝ) 0, z ^ 2 ∂X.ν with hI2
  set ν1 := (X.ν (Iic (-1))).toReal with hν1
  have hI2n : 0 ≤ I2 := integral_nonneg fun z => sq_nonneg z
  have hν1n : 0 ≤ ν1 := ENNReal.toReal_nonneg
  refine ⟨X.σ ^ 2 / 2 + |X.c| + I2 + 2 * ν1, by positivity, ?_⟩
  intro Δ η y hΔ hη hb
  obtain ⟨hint, hbd⟩ := ge_perturb_core X Δ η y hΔ hη hb
  refine ⟨hint, ?_⟩
  have t1 : |X.σ ^ 2 / 2 * iteratedDeriv 2 Δ y| ≤ X.σ ^ 2 / 2 * η := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hb y le_rfl).2.2 (by positivity)
  have t2 : |X.c * deriv Δ y| ≤ |X.c| * η := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb y le_rfl).2.1 (abs_nonneg _)
  unfold SpectrallyNegativeLevy.generator
  have h3 := abs_add_three (X.σ ^ 2 / 2 * iteratedDeriv 2 Δ y) (X.c * deriv Δ y)
    (∫ z in Iio 0, SpectrallyNegativeLevy.generatorIntegrand Δ y z ∂X.ν)
  have hK : (X.σ ^ 2 / 2 + |X.c| + I2 + 2 * ν1) * η =
      X.σ ^ 2 / 2 * η + |X.c| * η + (η * I2 + 2 * η * ν1) := by ring
  rw [hK]
  linarith

end AD3
end


section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AD3
open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

private lemma gw_continuous {X : SpectrallyNegativeLevy P 𝓕} {q : ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hw : GoodW X q w C) : Continuous w := by
  obtain ⟨hc, h0, hneg, -⟩ := hw
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have : w =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hy] with z hz using hneg z hz
    exact continuousAt_const.congr this.symm
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · have heq : EqOn w (fun _ => (0 : ℝ)) (Iic 0) := by
        intro z hz
        rcases lt_or_eq_of_le (mem_Iic.mp hz) with hz' | hz'
        · exact hneg z hz'
        · rw [hz']; exact h0
      exact ((continuousOn_const (c := (0 : ℝ))).congr heq).continuousWithinAt (mem_Iic.mpr le_rfl)
    · exact hc 0 (mem_Ici.mpr le_rfl)
  · exact (hc y (le_of_lt hy)).continuousAt (Ici_mem_nhds hy)

private lemma gw_d1 {X : SpectrallyNegativeLevy P 𝓕} {q : ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hw : GoodW X q w C) : ContDiffOn ℝ 1 (deriv w) (Ioi 0) :=
  hw.2.2.2.1.deriv_of_isOpen isOpen_Ioi (by norm_num)

private lemma gw_diff {X : SpectrallyNegativeLevy P 𝓕} {q : ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hw : GoodW X q w C) {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ w y :=
  (hw.2.2.2.1.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hy)

private lemma gw_diff1 {X : SpectrallyNegativeLevy P 𝓕} {q : ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hw : GoodW X q w C) {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ (deriv w) y :=
  ((gw_d1 hw).differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hy)

private lemma gw_dd_cont {X : SpectrallyNegativeLevy P 𝓕} {q : ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hw : GoodW X q w C) : ContinuousOn (deriv (deriv w)) (Ioi 0) :=
  (gw_d1 hw).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl

private lemma gw_integrand_meas {f : ℝ → ℝ} (hf : Measurable f) (y : ℝ) :
    Measurable (SpectrallyNegativeLevy.generatorIntegrand f y) := by
  unfold SpectrallyNegativeLevy.generatorIntegrand
  exact ((hf.comp (measurable_const_add y)).sub measurable_const).sub
    ((measurable_const.mul measurable_id).mul (measurable_one.indicator measurableSet_Ioo))

private lemma gw_nu_min_integrable (X : SpectrallyNegativeLevy P 𝓕) :
    Integrable (fun z : ℝ => min 1 (z ^ 2)) X.ν := by
  refine ⟨(measurable_const.min (measurable_id.pow_const 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z => le_min zero_le_one (sq_nonneg z)))]
  exact X.ν_integrable

private lemma gw_dom {X : SpectrallyNegativeLevy P 𝓕} {q : ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hw : GoodW X q w C) {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Icc a b, ∀ z : ℝ, z < 0 →
      |SpectrallyNegativeLevy.generatorIntegrand w y z| ≤ K * min 1 (z ^ 2) := by
  have hc := gw_continuous hw
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a / 2) (b := b)).exists_bound_of_continuousOn
    ((gw_dd_cont hw).mono (fun u hu => show (0 : ℝ) < u by
      have := hu.1; linarith))
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨A', hA'⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    ((gw_d1 hw).continuousOn.mono (fun u hu => show (0 : ℝ) < u from lt_of_lt_of_le ha hu.1))
  set B' := max B 0
  set A0 := max A 0
  set A1 := max A' 0
  set δ := min (a / 2) 1 with hδdef
  have hδpos : 0 < δ := lt_min (half_pos ha) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδa : δ ≤ a / 2 := min_le_left _ _
  refine ⟨B' + (2 * A0 + A1) / δ ^ 2, by positivity, ?_⟩
  intro y hy z hz
  have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
  have hmin_nn : 0 ≤ min 1 (z ^ 2) := le_min zero_le_one (sq_nonneg z)
  have hB'nn : 0 ≤ B' := le_max_right _ _
  have hsecond_nn : 0 ≤ (2 * A0 + A1) / δ ^ 2 * min 1 (z ^ 2) := by positivity
  rw [add_mul]
  rcases lt_or_ge (-δ) z with hzδ | hzδ
  ·
    have hz1 : z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hind : (Ioo (-1 : ℝ) 1).indicator 1 z = (1 : ℝ) := by
      rw [Set.indicator_of_mem hz1]; rfl
    have hz2 : z ^ 2 ≤ 1 := by nlinarith
    have hminz : min 1 (z ^ 2) = z ^ 2 := min_eq_right hz2

    have hderivB : ∀ t ∈ Icc z 0, |deriv w (t + y) - deriv w y| ≤ B' * |z| := by
      intro t ht
      have hseg : ∀ u ∈ Icc (a / 2) b, DifferentiableAt ℝ (deriv w) u := fun u hu =>
        gw_diff1 hw (by have := hu.1; linarith)
      have hbd : ∀ u ∈ Icc (a / 2) b, ‖deriv (deriv w) u‖ ≤ B' := fun u hu =>
        le_trans (hB u hu) (le_max_left _ _)
      have hyI : y ∈ Icc (a / 2) b := ⟨by linarith [hy.1], hy.2⟩
      have htyI : t + y ∈ Icc (a / 2) b := ⟨by linarith [ht.1, hy.1], by linarith [ht.2, hy.2]⟩
      have := Convex.norm_image_sub_le_of_norm_deriv_le hseg hbd (convex_Icc _ _) hyI htyI
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
      refine le_trans this (mul_le_mul_of_nonneg_left ?_ hB'nn)
      rw [add_sub_cancel_right, abs_of_nonpos ht.2, abs_of_neg hz]
      linarith [ht.1]
    set φ : ℝ → ℝ := fun t => w (t + y) - deriv w y * t with hφ
    have hφd : ∀ t ∈ Icc z 0, HasDerivAt φ (deriv w (t + y) - deriv w y) t := by
      intro t ht
      have h1 : HasDerivAt (fun t => w (t + y)) (deriv w (t + y)) t :=
        ((gw_diff hw (by linarith [ht.1, hy.1, hδa] : (0:ℝ) < t + y)).hasDerivAt).comp_add_const t y
      have h2 : HasDerivAt (fun t => deriv w y * t) (deriv w y * 1) t :=
        (hasDerivAt_id t).const_mul (deriv w y)
      have := h1.sub h2
      simp only [mul_one] at this
      exact this
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc z 0) (f := φ) (C := B' * |z|)
      (fun t ht => (hφd t ht).differentiableAt)
      (fun t ht => by rw [(hφd t ht).deriv, Real.norm_eq_abs]; exact hderivB t ht)
      (convex_Icc _ _) (right_mem_Icc.mpr (le_of_lt hz)) (left_mem_Icc.mpr (le_of_lt hz))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
    have hφeq : φ z - φ 0 = SpectrallyNegativeLevy.generatorIntegrand w y z := by
      simp only [hφ, SpectrallyNegativeLevy.generatorIntegrand, hind, zero_add, mul_zero, sub_zero,
        mul_one]
      rw [add_comm z y]; ring
    rw [← hφeq]
    have : B' * |z| * |z| = B' * min 1 (z ^ 2) := by
      rw [hminz, mul_assoc, ← sq, sq_abs]
    linarith
  ·
    have hind : |z * (Ioo (-1 : ℝ) 1).indicator 1 z| ≤ 1 := by
      by_cases hzm : z ∈ Ioo (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hzm, Pi.one_apply, mul_one]
        exact le_of_lt (abs_lt.mpr ⟨hzm.1, hzm.2⟩)
      · rw [Set.indicator_of_notMem hzm, mul_zero, abs_zero]; exact zero_le_one
    have hwyz : |w (y + z)| ≤ A0 := by
      rcases lt_or_ge (y + z) 0 with h | h
      · rw [hw.2.2.1 _ h, abs_zero]; exact le_max_right _ _
      · have := hA (y + z) ⟨h, by linarith [hy.2]⟩
        rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
    have hwy : |w y| ≤ A0 := by
      have := hA y ⟨le_of_lt hy0, hy.2⟩
      rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
    have hdwy : |deriv w y| ≤ A1 := by
      have := hA' y hy
      rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
    have hA1nn : 0 ≤ A1 := le_max_right _ _
    have hint : |SpectrallyNegativeLevy.generatorIntegrand w y z| ≤ 2 * A0 + A1 := by
      unfold SpectrallyNegativeLevy.generatorIntegrand
      have h3 : |deriv w y * z * (Ioo (-1 : ℝ) 1).indicator 1 z| ≤ A1 := by
        rw [mul_assoc, abs_mul]
        calc |deriv w y| * |z * (Ioo (-1 : ℝ) 1).indicator 1 z| ≤ A1 * 1 :=
              mul_le_mul hdwy hind (abs_nonneg _) hA1nn
          _ = A1 := mul_one _
      calc |w (y + z) - w y - deriv w y * z * (Ioo (-1 : ℝ) 1).indicator 1 z|
          ≤ |w (y + z) - w y| + |deriv w y * z * (Ioo (-1 : ℝ) 1).indicator 1 z| := abs_sub _ _
        _ ≤ |w (y + z)| + |w y| + |deriv w y * z * (Ioo (-1 : ℝ) 1).indicator 1 z| := by
            gcongr; exact abs_sub _ _
        _ ≤ 2 * A0 + A1 := by linarith
    have hδ2 : δ ^ 2 ≤ min 1 (z ^ 2) := le_min (by nlinarith) (by nlinarith)
    have hδ2pos : 0 < δ ^ 2 := by positivity
    have hkey : 2 * A0 + A1 ≤ (2 * A0 + A1) / δ ^ 2 * min 1 (z ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ2pos]
      exact mul_le_mul_of_nonneg_left hδ2 (by positivity)
    have : 0 ≤ B' * min 1 (z ^ 2) := mul_nonneg hB'nn hmin_nn
    linarith

theorem goodW_nonneg {X : SpectrallyNegativeLevy P 𝓕} {q : ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hw : GoodW X q w C) : ∀ y : ℝ, 0 ≤ w y := by
  intro y
  rcases lt_or_ge y 0 with hy | hy
  · rw [hw.2.2.1 y hy]
  · have hc := gw_continuous hw
    have hmono : MonotoneOn (fun t => w t - t) (Icc 0 y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      · exact (hc.sub continuous_id).continuousOn
      · rw [interior_Icc]; intro t ht
        exact ((gw_diff hw ht.1).sub differentiableAt_id).differentiableWithinAt
      · rw [interior_Icc]; intro t ht
        have : deriv (fun t => w t - t) t = deriv w t - 1 := by
          exact ((gw_diff hw ht.1).hasDerivAt.sub (hasDerivAt_id' t)).deriv
        rw [this]
        linarith [hw.2.2.2.2.1 t ht.1]
    have := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
    simp only [hw.2.1] at this
    linarith

theorem goodW_genIntegrable {X : SpectrallyNegativeLevy P 𝓕} {q : ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hw : GoodW X q w C) : ∀ y : ℝ, 0 < y → X.GeneratorIntegrable w y := by
  intro y hy
  obtain ⟨K, _, hb⟩ := gw_dom hw hy le_rfl
  unfold SpectrallyNegativeLevy.GeneratorIntegrable
  refine Integrable.mono' ((gw_nu_min_integrable X).const_mul K).integrableOn
    (gw_integrand_meas (gw_continuous hw).measurable y).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Iio).2 (Eventually.of_forall fun z hz => ?_)
  rw [Real.norm_eq_abs]; exact hb y ⟨le_rfl, le_rfl⟩ z hz

theorem goodW_gen_continuousAt {X : SpectrallyNegativeLevy P 𝓕} {q : ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hw : GoodW X q w C) : ∀ y₀ : ℝ, 0 < y₀ → ContinuousAt (fun y => X.generator w y) y₀ := by
  intro y₀ hy₀
  have hcont := gw_continuous hw
  have h2 : ContinuousAt (fun y => iteratedDeriv 2 w y) y₀ := by
    have : iteratedDeriv 2 w = deriv (deriv w) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [this]; exact (gw_dd_cont hw).continuousAt (Ioi_mem_nhds hy₀)
  have h1 : ContinuousAt (deriv w) y₀ := (gw_d1 hw).continuousOn.continuousAt (Ioi_mem_nhds hy₀)
  obtain ⟨K, _, hb⟩ := gw_dom hw (half_pos hy₀) (show y₀ / 2 ≤ y₀ + 1 by linarith)
  have hint : ContinuousAt (fun y => ∫ z in Iio (0 : ℝ),
      SpectrallyNegativeLevy.generatorIntegrand w y z ∂X.ν) y₀ := by
    apply continuousAt_of_dominated (bound := fun z => K * min 1 (z ^ 2))
    · exact Eventually.of_forall fun y =>
        (gw_integrand_meas hcont.measurable y).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (show y₀ / 2 < y₀ by linarith)
        (show y₀ < y₀ + 1 by linarith)] with y hy
      refine (ae_restrict_iff' measurableSet_Iio).2 (Eventually.of_forall fun z hz => ?_)
      rw [Real.norm_eq_abs]; exact hb y hy z hz
    · exact ((gw_nu_min_integrable X).const_mul K).integrableOn
    · refine Eventually.of_forall fun z => ?_
      unfold SpectrallyNegativeLevy.generatorIntegrand
      exact (((hcont.comp (continuous_add_const z)).continuousAt).sub hcont.continuousAt).sub
        ((h1.mul continuousAt_const).mul continuousAt_const)
  unfold SpectrallyNegativeLevy.generator
  exact ((continuousAt_const.mul h2).add (continuousAt_const.mul h1)).add hint

private lemma gw_integrand_shift (f : ℝ → ℝ) (r y : ℝ) :
    SpectrallyNegativeLevy.generatorIntegrand (fun z => f (z + r)) y =
      SpectrallyNegativeLevy.generatorIntegrand f (y + r) := by
  funext z
  unfold SpectrallyNegativeLevy.generatorIntegrand
  simp only [deriv_comp_add_const, add_right_comm y z r]

theorem genIntegrable_shift (X : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (r y : ℝ) :
    X.GeneratorIntegrable (fun z => f (z + r)) y ↔ X.GeneratorIntegrable f (y + r) := by
  unfold SpectrallyNegativeLevy.GeneratorIntegrable
  rw [gw_integrand_shift]

theorem gen_shift (X : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (r y : ℝ) :
    X.generator (fun z => f (z + r)) y = X.generator f (y + r) := by
  unfold SpectrallyNegativeLevy.generator
  rw [gw_integrand_shift, deriv_comp_add_const, iteratedDeriv_comp_add_const]

theorem gen_le_of_eventuallyEq_of_le (X : SpectrallyNegativeLevy P 𝓕) (f g : ℝ → ℝ) (y : ℝ)
    (hfg : f =ᶠ[𝓝 y] g) (hle : ∀ z, f z ≤ g z)
    (hf : X.GeneratorIntegrable f y) (hg : X.GeneratorIntegrable g y) :
    X.generator f y ≤ X.generator g y := by
  have h0 : f y = g y := hfg.eq_of_nhds
  have h1 : deriv f y = deriv g y := hfg.deriv_eq
  have h2 : iteratedDeriv 2 f y = iteratedDeriv 2 g y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact hfg.deriv.deriv_eq
  have hI : ∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand f y z ∂X.ν ≤
      ∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand g y z ∂X.ν := by
    refine setIntegral_mono hf hg (fun z => ?_)
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [h0, h1]; linarith [hle (y + z)]
  unfold SpectrallyNegativeLevy.generator
  rw [h1, h2]
  linarith

end AD3
end


section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AD3
open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

namespace ApproxAux

lemma deriv_eq_zero_of_lt {F : ℝ → ℝ} {R : ℝ} (hR : ∀ y ≤ R, F y = 0) {y : ℝ} (hy : y < R) :
    deriv F y = 0 := by
  have h : F =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [Iio_mem_nhds hy] with z hz using hR z (le_of_lt hz)
  rw [h.deriv_eq]; simp

lemma deriv2_eq_zero_of_lt {F : ℝ → ℝ} {R : ℝ} (hR : ∀ y ≤ R, F y = 0) {y : ℝ} (hy : y < R) :
    deriv (deriv F) y = 0 := by
  have h : deriv F =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [Iio_mem_nhds hy] with z hz using deriv_eq_zero_of_lt hR hz
  rw [h.deriv_eq]; simp

lemma hasDerivAt_G0 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) (u : ℝ) :
    HasDerivAt (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v))
      (if u ≤ 0 then 0 else deriv F (Real.log u) / u) u := by
  by_cases hu : u ≤ 0
  · rw [if_pos hu]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v)) =ᶠ[𝓝 u] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        exact hR _ (le_of_lt ((Real.log_lt_iff_lt_exp h).2 hv))
    exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq hE
  · push Not at hu
    rw [if_neg (not_le.2 hu)]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v)) =ᶠ[𝓝 u]
        fun v => F (Real.log v) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hd : HasDerivAt (fun v => F (Real.log v)) (deriv F (Real.log u) * u⁻¹) u :=
      ((hF.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp u
        (Real.hasDerivAt_log hu.ne')
    rw [div_eq_mul_inv]
    exact hd.congr_of_eventuallyEq hE

lemma hasDerivAt_G1 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) (u : ℝ) :
    HasDerivAt (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v)
      (if u ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log u) - deriv F (Real.log u)) / u ^ 2) u := by
  by_cases hu : u ≤ 0
  · rw [if_pos hu]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v) =ᶠ[𝓝 u]
        fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        rw [deriv_eq_zero_of_lt hR ((Real.log_lt_iff_lt_exp h).2 hv), zero_div]
    exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq hE
  · push Not at hu
    rw [if_neg (not_le.2 hu)]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v) =ᶠ[𝓝 u]
        fun v => deriv F (Real.log v) / v := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hdiff : Differentiable ℝ (deriv F) := by
      have := hF.differentiable_iteratedDeriv 1 (by norm_num)
      rwa [iteratedDeriv_one] at this
    have hd : HasDerivAt (fun v => deriv F (Real.log v)) (deriv (deriv F) (Real.log u) * u⁻¹) u :=
      (hdiff.differentiableAt.hasDerivAt).comp u (Real.hasDerivAt_log hu.ne')
    have hq := hd.div (hasDerivAt_id' u) hu.ne'
    have hval : (deriv (deriv F) (Real.log u) * u⁻¹ * u - deriv F (Real.log u) * 1) / u ^ 2 =
        (iteratedDeriv 2 F (Real.log u) - deriv F (Real.log u)) / u ^ 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      congr 1
      field_simp
    rw [hval] at hq
    exact hq.congr_of_eventuallyEq hE

lemma continuous_G2 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) :
    Continuous (fun v : ℝ => if v ≤ 0 then 0 else
      (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u ≤ 0
  · have hE : (fun v : ℝ => if v ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) =ᶠ[𝓝 u]
        fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        have hl : Real.log v < R := (Real.log_lt_iff_lt_exp h).2 hv
        rw [iteratedDeriv_succ, iteratedDeriv_one, deriv2_eq_zero_of_lt hR hl,
          deriv_eq_zero_of_lt hR hl]
        simp
    exact continuousAt_const.congr hE.symm
  · push Not at hu
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) =ᶠ[𝓝 u]
        fun v => (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hc2 : Continuous (iteratedDeriv 2 F) := hF.continuous_iteratedDeriv 2 le_rfl
    have hc1 : Continuous (deriv F) := by
      have := hF.continuous_iteratedDeriv 1 (by norm_num)
      rwa [iteratedDeriv_one] at this
    have hlog : ContinuousAt Real.log u := Real.continuousAt_log hu.ne'
    have hc : ContinuousAt
        (fun v => (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) u :=
      ((hc2.continuousAt.comp hlog).sub (hc1.continuousAt.comp hlog)).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 hu.ne')
    exact hc.congr hE.symm

end ApproxAux

theorem exists_expSum_C2_approx (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (R : ℝ)
    (hR : ∀ y ≤ R, F y = 0) (M η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ), ∀ y ≤ M,
      |F y - expSum a y| ≤ η ∧ |deriv F y - deriv (expSum a) y| ≤ η ∧
        |iteratedDeriv 2 F y - iteratedDeriv 2 (expSum a) y| ≤ η := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp M := ⟨_, rfl⟩
  have hEpos : 0 < E := hE ▸ Real.exp_pos M
  obtain ⟨G0, hG0⟩ : ∃ G : ℝ → ℝ, G = fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v) :=
    ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G : ℝ → ℝ,
      G = fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G : ℝ → ℝ, G = fun v : ℝ => if v ≤ 0 then 0 else
      (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2 := ⟨_, rfl⟩
  have hd0 : ∀ u, HasDerivAt G0 (G1 u) u := by
    intro u; rw [hG0, hG1]; exact ApproxAux.hasDerivAt_G0 hF hR u
  have hd1 : ∀ u, HasDerivAt G1 (G2 u) u := by
    intro u; rw [hG1, hG2]; exact ApproxAux.hasDerivAt_G1 hF hR u
  have hc2 : Continuous G2 := by rw [hG2]; exact ApproxAux.continuous_G2 hF hR
  have hG0z : G0 0 = 0 := by rw [hG0]; simp
  have hG1z : G1 0 = 0 := by rw [hG1]; simp

  have hFid0 : ∀ y, F y = G0 (Real.exp y) := by
    intro y; rw [hG0]; simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
  have hFid1 : ∀ y, deriv F y = G1 (Real.exp y) * Real.exp y := by
    intro y; rw [hG1]
    simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
    field_simp
  have hFid2 : ∀ y, iteratedDeriv 2 F y =
      G2 (Real.exp y) * Real.exp y ^ 2 + G1 (Real.exp y) * Real.exp y := by
    intro y; rw [hG1, hG2]
    simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
    field_simp
    ring

  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = η / (2 * E ^ 2 + 1) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hεeq : ε * (2 * E ^ 2 + 1) = η := by rw [hε]; field_simp
  let G2map : C(Icc (0:ℝ) E, ℝ) := ⟨fun t => G2 t.1, hc2.comp continuous_subtype_val⟩
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_continuousMap 0 E G2map ε hεpos
  have hQ_pt : ∀ t ∈ Icc (0 : ℝ) E, |Q.eval t - G2 t| ≤ ε := by
    intro t ht
    have hle := ContinuousMap.norm_coe_le_norm (Q.toContinuousMapOn (Icc 0 E) - G2map) ⟨t, ht⟩
    have hval : (Q.toContinuousMapOn (Icc 0 E) - G2map) ⟨t, ht⟩ = Q.eval t - G2 t := by
      simp [G2map, Polynomial.toContinuousMapOn]
    rw [hval, Real.norm_eq_abs] at hle
    exact le_of_lt (lt_of_le_of_lt hle hQ)

  set n := Q.natDegree with hn
  obtain ⟨P1, hP1def⟩ : ∃ P : Polynomial ℝ, P = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (Q.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1) := ⟨_, rfl⟩
  obtain ⟨P0, hP0def⟩ : ∃ P : Polynomial ℝ, P = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (Q.coeff k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * Polynomial.X ^ (k + 2) :=
    ⟨_, rfl⟩
  have hP1 : Polynomial.derivative P1 = Q := by
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow]
    rw [hP1def, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
    congr 2
    push_cast
    field_simp
  have hP0 : Polynomial.derivative P0 = P1 := by
    rw [hP1def, hP0def, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.derivative_C_mul_X_pow, show k + 2 - 1 = k + 1 by omega]
    congr 2
    push_cast
    field_simp
  have hP1z : P1.eval 0 = 0 := by
    rw [hP1def, Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun k _ => by simp
  have hP0z : P0.eval 0 = 0 := by
    rw [hP0def, Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun k _ => by simp

  have hD1 : ∀ u ∈ Icc (0:ℝ) E, |G1 u - P1.eval u| ≤ ε * u := by
    intro u hu
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun v => G1 v - P1.eval v)
      (f' := fun v => G2 v - Q.eval v) (C := ε)
      (fun x _ => ((hd1 x).sub (by simpa [hP1] using P1.hasDerivAt x)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact hQ_pt x (Ico_subset_Icc_self hx)) u hu
    simpa [hP1z, hG1z, Real.norm_eq_abs] using h
  have hD0 : ∀ u ∈ Icc (0:ℝ) E, |G0 u - P0.eval u| ≤ ε * E * u := by
    intro u hu
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun v => G0 v - P0.eval v)
      (f' := fun v => G1 v - P1.eval v) (C := ε * E)
      (fun x _ => ((hd0 x).sub (by simpa [hP0] using P0.hasDerivAt x)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        have hx' := Ico_subset_Icc_self hx
        exact (hD1 x hx').trans
          (mul_le_mul_of_nonneg_left hx'.2 hεpos.le)) u hu
    simpa [hP0z, hG0z, Real.norm_eq_abs] using h

  set N := P0.natDegree with hN
  refine ⟨N, fun k => P0.coeff k, ?_⟩
  have hexp : expSum (fun k : Fin (N + 1) => P0.coeff k) = fun y => P0.eval (Real.exp y) := by
    funext y
    unfold expSum
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Real.exp_nat_mul]
  have hg1 : ∀ y, HasDerivAt (fun y => P0.eval (Real.exp y))
      (P1.eval (Real.exp y) * Real.exp y) y := by
    intro y
    have h := (P0.hasDerivAt (Real.exp y)).comp y (Real.hasDerivAt_exp y)
    rw [hP0] at h
    exact h
  have hderiv_g : deriv (fun y => P0.eval (Real.exp y)) =
      fun y => P1.eval (Real.exp y) * Real.exp y := funext fun y => (hg1 y).deriv
  have hg2 : ∀ y, HasDerivAt (fun y => P1.eval (Real.exp y) * Real.exp y)
      (Q.eval (Real.exp y) * Real.exp y * Real.exp y + P1.eval (Real.exp y) * Real.exp y) y := by
    intro y
    have h1 := (P1.hasDerivAt (Real.exp y)).comp y (Real.hasDerivAt_exp y)
    rw [hP1] at h1
    exact h1.mul (Real.hasDerivAt_exp y)
  have hiter_g : ∀ y, iteratedDeriv 2 (fun y => P0.eval (Real.exp y)) y =
      Q.eval (Real.exp y) * Real.exp y * Real.exp y + P1.eval (Real.exp y) * Real.exp y := by
    intro y
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_g]
    exact (hg2 y).deriv
  intro y hy
  rw [hexp]
  have hu0 : 0 < Real.exp y := Real.exp_pos y
  have huE : Real.exp y ≤ E := hE ▸ Real.exp_le_exp.2 hy
  have huI : Real.exp y ∈ Icc (0:ℝ) E := ⟨hu0.le, huE⟩
  set u := Real.exp y with hu
  have b0 := hD0 u huI
  have b1 := hD1 u huI
  have b2 : |Q.eval u - G2 u| ≤ ε := hQ_pt u huI
  have hE2 : 0 ≤ ε * E ^ 2 := by positivity
  have hεE : ε * E ^ 2 ≤ η := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hFid0]
    calc |G0 u - P0.eval u| ≤ ε * E * u := b0
      _ ≤ ε * E * E := mul_le_mul_of_nonneg_left huE (by positivity)
      _ = ε * E ^ 2 := by ring
      _ ≤ η := hεE
  · rw [hFid1, hderiv_g]
    simp only
    rw [← hu]
    calc |G1 u * u - P1.eval u * u| = |G1 u - P1.eval u| * u := by
          rw [← sub_mul, abs_mul, abs_of_pos hu0]
      _ ≤ ε * u * u := mul_le_mul_of_nonneg_right b1 hu0.le
      _ ≤ ε * E * E := by
          have : u * u ≤ E * E := mul_le_mul huE huE hu0.le hEpos.le
          nlinarith
      _ = ε * E ^ 2 := by ring
      _ ≤ η := hεE
  · rw [hFid2, hiter_g]
    rw [← hu]
    have hrw : G2 u * u ^ 2 + G1 u * u - (Q.eval u * u * u + P1.eval u * u) =
        (G2 u - Q.eval u) * u ^ 2 + (G1 u - P1.eval u) * u := by ring
    rw [hrw]
    have hA : |(G2 u - Q.eval u) * u ^ 2| ≤ ε * E ^ 2 := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (by positivity : (0:ℝ) ≤ u ^ 2)]
      have : u ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hu0.le huE 2
      calc |Q.eval u - G2 u| * u ^ 2 ≤ ε * u ^ 2 :=
            mul_le_mul_of_nonneg_right b2 (by positivity)
        _ ≤ ε * E ^ 2 := mul_le_mul_of_nonneg_left this hεpos.le
    have hB : |(G1 u - P1.eval u) * u| ≤ ε * E ^ 2 := by
      rw [abs_mul, abs_of_pos hu0]
      calc |G1 u - P1.eval u| * u ≤ ε * u * u := mul_le_mul_of_nonneg_right b1 hu0.le
        _ ≤ ε * E ^ 2 := by
          have : u * u ≤ E * E := mul_le_mul huE huE hu0.le hEpos.le
          nlinarith
    calc |(G2 u - Q.eval u) * u ^ 2 + (G1 u - P1.eval u) * u|
        ≤ |(G2 u - Q.eval u) * u ^ 2| + |(G1 u - P1.eval u) * u| := abs_add_le _ _
      _ ≤ ε * E ^ 2 + ε * E ^ 2 := add_le_add hA hB
      _ ≤ η := by nlinarith

end AD3
end


section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AD3
open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

noncomputable def anCut (r₀ y : ℝ) : ℝ := Real.smoothTransition ((y + 7 * r₀ / 8) / (r₀ / 4))

lemma anCut_contDiff (r₀ : ℝ) : ContDiff ℝ 2 (anCut r₀) := by
  unfold anCut
  exact (Real.smoothTransition.contDiff (n := 2)).comp
    ((contDiff_id.add contDiff_const).div_const _)

lemma anCut_zero {r₀ y : ℝ} (hr : 0 < r₀) (hy : y ≤ -(7 * r₀ / 8)) : anCut r₀ y = 0 := by
  unfold anCut
  apply Real.smoothTransition.zero_of_nonpos
  rw [div_nonpos_iff]
  right
  constructor <;> linarith

lemma anCut_one {r₀ y : ℝ} (hr : 0 < r₀) (hy : -(5 * r₀ / 8) ≤ y) : anCut r₀ y = 1 := by
  unfold anCut
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  linarith

noncomputable def anF (w : ℝ → ℝ) (r₀ y : ℝ) : ℝ := anCut r₀ y * w (y + r₀)

lemma anF_props {X : SpectrallyNegativeLevy P 𝓕} {q : ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hw : GoodW X q w C) {r₀ : ℝ} (hr : 0 < r₀) :
    ContDiff ℝ 2 (anF w r₀) ∧ (∀ y ≤ -(7 * r₀ / 8), anF w r₀ y = 0) ∧
    (∀ y, -(r₀ / 2) ≤ y → anF w r₀ =ᶠ[𝓝 y] fun z => w (z + r₀)) ∧
    (∀ y, 0 ≤ anF w r₀ y) ∧ (∀ y, anF w r₀ y ≤ w (y + r₀)) := by
  have hC2 : ContDiffOn ℝ 2 w (Ioi 0) := hw.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y0
    by_cases h : -r₀ < y0
    · have hw : ContDiffAt ℝ 2 (fun z => w (z + r₀)) y0 := by
        have : ContDiffAt ℝ 2 w (y0 + r₀) := hC2.contDiffAt (Ioi_mem_nhds (by linarith))
        exact this.comp y0 (contDiffAt_id.add contDiffAt_const)
      exact (anCut_contDiff r₀).contDiffAt.mul hw
    · push Not at h
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show y0 < -(7 * r₀ / 8) by linarith)] with z hz
      simp [anF, anCut_zero hr (le_of_lt hz)]
  · intro y hy
    simp [anF, anCut_zero hr hy]
  · intro y hy
    filter_upwards [Ioi_mem_nhds (show -(5 * r₀ / 8) < y by linarith)] with z hz
    simp [anF, anCut_one hr (le_of_lt hz)]
  · intro y
    exact mul_nonneg (Real.smoothTransition.nonneg _) (goodW_nonneg hw _)
  · intro y
    exact mul_le_of_le_one_left (goodW_nonneg hw _) (Real.smoothTransition.le_one _)

theorem exists_expSum (X : SpectrallyNegativeLevy P 𝓕) {q : ℝ} (hq : 0 < q) {w : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C) (hw : GoodW X q w C) {x : ℝ} (hx : 0 ≤ x) (hxC : x ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ) (r : ℝ), 0 < r ∧ r ≤ 1 ∧
      expSum a x ≤ w x + ε ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ C + 1 → (1 - ε) * (v - u) ≤ expSum a v - expSum a u) ∧
      (∀ y : ℝ, y ≤ C + 1 → -ε ≤ expSum a y) ∧
      (∀ y : ℝ, -r ≤ y → y ≤ C + r → expSumL X q a y ≤ ε) := by
  obtain ⟨hcont, _h00, _hneg, _hC2, hgrad, hgen⟩ := id hw

  have hwC : ContinuousAt w C := hcont.continuousAt (Ici_mem_nhds hC)
  have hfC : ContinuousAt (fun y => X.generator w y - q * w y) C :=
    (goodW_gen_continuousAt hw C hC).sub (continuousAt_const.mul hwC)
  have hfC0 : X.generator w C - q * w C ≤ 0 := by
    have ht : Tendsto (fun y => X.generator w y - q * w y) (𝓝[<] C)
        (𝓝 (X.generator w C - q * w C)) := hfC.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hC] with y hy
    exact hgen y hy.1 hy.2
  have hev : ∀ᶠ y in 𝓝 C, X.generator w y - q * w y < ε / 2 :=
    hfC.tendsto.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hev

  obtain ⟨δ₂, hδ₂, hδ₂b⟩ := Metric.continuousWithinAt_iff.mp (hcont x hx) (ε / 2) (by linarith)
  set r₀ : ℝ := min 1 (min (δ / 4) (δ₂ / 2)) with hr₀def
  have hr₀ : 0 < r₀ := lt_min one_pos (lt_min (by linarith) (by linarith))
  have hr₀1 : r₀ ≤ 1 := min_le_left _ _
  have hr₀δ : r₀ ≤ δ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr₀δ₂ : r₀ ≤ δ₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hwxr : w (x + r₀) ≤ w x + ε / 2 := by
    have h1 := hδ₂b (show x + r₀ ∈ Ici (0 : ℝ) from mem_Ici.mpr (by linarith))
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at h1
    linarith [le_abs_self (w (x + r₀) - w x)]
  have hgenb : ∀ u : ℝ, r₀ / 2 ≤ u → u ≤ C + 3 * r₀ / 2 →
      X.generator w u - q * w u ≤ ε / 2 := by
    intro u hu1 hu2
    by_cases huC : u < C
    · have := hgen u (by linarith) huC
      linarith
    · have := hδb (show dist u C < δ by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact this.le
  obtain ⟨hFcd, hF0, hFeq, hFnn, hFle⟩ := anF_props hw hr₀
  obtain ⟨K, hK0, hK⟩ := gen_perturb X
  set η : ℝ := min (ε / 2) (ε / (2 * (K + |q| + 1))) with hηdef
  have hKq : 0 < K + |q| + 1 := by positivity
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηK : (K + |q|) * η ≤ ε / 2 := by
    have h1 : η ≤ ε / (2 * (K + |q| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨N, a, ha⟩ := exists_expSum_C2_approx (anF w r₀) hFcd (-(7 * r₀ / 8)) hF0 (C + 1) η hη
  have hgcd := expSum_contDiff a
  have hgd : Differentiable ℝ (expSum a) := hgcd.differentiable (by norm_num)
  have hFd : Differentiable ℝ (anF w r₀) := hFcd.differentiable (by norm_num)
  have hFval : ∀ y, -(r₀ / 2) ≤ y → anF w r₀ y = w (y + r₀) := fun y hy => (hFeq y hy).self_of_nhds
  refine ⟨N, a, r₀ / 2, by positivity, by linarith, ?_, ?_, ?_, ?_⟩
  ·
    have h1 := (ha x (by linarith)).1
    rw [hFval x (by linarith)] at h1
    linarith [abs_le.mp h1]
  ·
    intro u v hu huv hv
    have hder : ∀ z ∈ Icc (0 : ℝ) (C + 1), 1 - ε ≤ deriv (expSum a) z := by
      intro z hz
      have h1 := (ha z hz.2).2.1
      have h2 : deriv (anF w r₀) z = deriv w (z + r₀) := by
        rw [(hFeq z (by linarith [hz.1])).deriv_eq]
        exact deriv_comp_add_const w r₀ z
      have h3 := hgrad (z + r₀) (by linarith [hz.1])
      rw [h2] at h1
      linarith [abs_le.mp h1]
    exact (convex_Icc (0 : ℝ) (C + 1)).mul_sub_le_image_sub_of_le_deriv
      hgd.continuous.continuousOn hgd.differentiableOn
      (fun z hz => hder z (interior_subset hz)) u ⟨hu, by linarith⟩ v ⟨by linarith, hv⟩ huv
  ·
    intro y hy
    have h1 := (ha y hy).1
    linarith [abs_le.mp h1, hFnn y]
  ·
    intro y hy1 hy2
    have hy1' : -(r₀ / 2) ≤ y := hy1
    have hyM : y ≤ C + 1 := by linarith
    set Δ : ℝ → ℝ := expSum a - anF w r₀ with hΔdef
    have hΔcd : ContDiff ℝ 2 Δ := hgcd.sub hFcd
    have hΔb : ∀ z ≤ y, |Δ z| ≤ η ∧ |deriv Δ z| ≤ η ∧ |iteratedDeriv 2 Δ z| ≤ η := by
      intro z hz
      obtain ⟨b1, b2, b3⟩ := ha z (by linarith)
      refine ⟨?_, ?_, ?_⟩
      · simp only [hΔdef, Pi.sub_apply]
        rw [abs_sub_comm]; exact b1
      · have hd : deriv Δ z = deriv (expSum a) z - deriv (anF w r₀) z :=
          deriv_sub (hgd z) (hFd z)
        rw [hd, abs_sub_comm]; exact b2
      · have hd : iteratedDeriv 2 Δ z = iteratedDeriv 2 (expSum a) z - iteratedDeriv 2 (anF w r₀) z :=
          iteratedDeriv_sub hgcd.contDiffAt hFcd.contDiffAt
        rw [hd, abs_sub_comm]; exact b3
    obtain ⟨hΔi, hΔg⟩ := hK Δ η y hΔcd hη.le hΔb
    obtain ⟨hgi, hgeq⟩ := gen_expSum X q a y
    have hFeqΔ : anF w r₀ = expSum a - Δ := by
      funext z; simp [hΔdef]
    obtain ⟨hFi, hFgen⟩ := gen_sub X (expSum a) Δ y hgcd hΔcd hgi hΔi
    rw [← hFeqΔ] at hFi hFgen
    have hshI : X.GeneratorIntegrable (fun z => w (z + r₀)) y :=
      (genIntegrable_shift X w r₀ y).mpr (goodW_genIntegrable hw (y + r₀) (by linarith))
    have hcmp := gen_le_of_eventuallyEq_of_le X (anF w r₀) (fun z => w (z + r₀)) y
      (hFeq y hy1') hFle hFi hshI
    rw [gen_shift] at hcmp
    have hFy := hFval y hy1'
    have hgy : |anF w r₀ y - expSum a y| ≤ η := (ha y hyM).1
    have hfb := hgenb (y + r₀) (by linarith) (by linarith)
    have hqη : q * anF w r₀ y - q * expSum a y ≤ |q| * η := by
      have h := mul_le_mul_of_nonneg_left hgy (abs_nonneg q)
      rw [← abs_mul] at h
      have h2 := le_abs_self (q * (anF w r₀ y - expSum a y))
      linarith [mul_sub q (anF w r₀ y) (expSum a y)]
    rw [hFy] at hqη
    rw [← hgeq]
    have hKη : K * η + |q| * η ≤ ε / 2 := by linarith [add_mul K |q| η]
    linarith [le_abs_self (X.generator Δ y)]

end AD3
end


section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AD3
open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

private lemma stp_Xm (X : SpectrallyNegativeLevy P 𝓕) (t : ℝ≥0) : Measurable (X.X t) :=
  (X.adapted t).mono (𝓕.le t) le_rfl

private lemma stp_incr (X : SpectrallyNegativeLevy P 𝓕) {s t : ℝ≥0} (hst : s ≤ t) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    Integrable (fun ω => Real.exp (θ * (X.X t ω - X.X s ω))) P ∧
      ∫ ω, Real.exp (θ * (X.X t ω - X.X s ω)) ∂P = Real.exp (((t : ℝ) - s) * X.ψ θ) := by
  have hid : IdentDistrib (fun ω => Real.exp (θ * (X.X t ω - X.X s ω)))
      (fun ω => Real.exp (θ * X.X (t - s) ω)) P P :=
    (X.stationaryIncrements s t hst).comp
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hl := X.laplace (t - s) θ hθ
  rw [NNReal.coe_sub hst] at hl
  exact ⟨hid.integrable_iff.mpr hl.1, hid.integral_eq.trans hl.2⟩

private lemma stp_sq (X : SpectrallyNegativeLevy P 𝓕) {s t : ℝ≥0} (hst : s ≤ t) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    Integrable (fun ω => (Real.exp (θ * (X.X t ω - X.X s ω)) - 1) ^ 2) P ∧
      ∫ ω, (Real.exp (θ * (X.X t ω - X.X s ω)) - 1) ^ 2 ∂P =
        Real.exp (((t : ℝ) - s) * X.ψ (2 * θ)) - 2 * Real.exp (((t : ℝ) - s) * X.ψ θ) + 1 := by
  have : IsProbabilityMeasure P := X.isProbability
  have key : ∀ y : ℝ, (Real.exp (θ * y) - 1) ^ 2 =
      Real.exp ((2 * θ) * y) - 2 * Real.exp (θ * y) + 1 := by
    intro y
    have : Real.exp ((2 * θ) * y) = Real.exp (θ * y) * Real.exp (θ * y) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  have h1 := stp_incr X hst hθ
  have h2 := stp_incr X hst (show 0 ≤ 2 * θ by linarith)
  have hfun : (fun ω => (Real.exp (θ * (X.X t ω - X.X s ω)) - 1) ^ 2) =
      fun ω => Real.exp ((2 * θ) * (X.X t ω - X.X s ω)) -
        2 * Real.exp (θ * (X.X t ω - X.X s ω)) + 1 := by
    funext ω; exact key _
  have hi2 : Integrable (fun ω => Real.exp ((2 * θ) * (X.X t ω - X.X s ω)) -
        2 * Real.exp (θ * (X.X t ω - X.X s ω))) P := h2.1.sub (h1.1.const_mul 2)
  have hi : Integrable (fun ω => Real.exp ((2 * θ) * (X.X t ω - X.X s ω)) -
        2 * Real.exp (θ * (X.X t ω - X.X s ω)) + 1) P :=
    hi2.add (integrable_const 1)
  rw [hfun]
  refine ⟨hi, ?_⟩
  rw [integral_add hi2 (integrable_const 1),
    integral_sub h2.1 (h1.1.const_mul 2), integral_const_mul, h1.2, h2.2]
  simp

private lemma stp_pw (X : SpectrallyNegativeLevy P 𝓕) (u : ℝ≥0) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun ω => Real.exp (k * X.X u ω) * (Real.exp (X.X u ω) - 1) ^ 2) P ∧
      ∫ ω, Real.exp (k * X.X u ω) * (Real.exp (X.X u ω) - 1) ^ 2 ∂P =
        Real.exp ((u : ℝ) * X.ψ (k + 2)) - 2 * Real.exp ((u : ℝ) * X.ψ (k + 1)) +
          Real.exp ((u : ℝ) * X.ψ k) := by
  have key : ∀ y : ℝ, Real.exp (k * y) * (Real.exp y - 1) ^ 2 =
      Real.exp ((k + 2) * y) - 2 * Real.exp ((k + 1) * y) + Real.exp (k * y) := by
    intro y
    rw [show (k + 2) * y = k * y + y + y by ring, show (k + 1) * y = k * y + y by ring]
    simp only [Real.exp_add]
    ring
  have h0 := X.laplace u k hk
  have h1 := X.laplace u (k + 1) (by linarith)
  have h2 := X.laplace u (k + 2) (by linarith)
  have hfun : (fun ω => Real.exp (k * X.X u ω) * (Real.exp (X.X u ω) - 1) ^ 2) =
      fun ω => Real.exp ((k + 2) * X.X u ω) - 2 * Real.exp ((k + 1) * X.X u ω) +
        Real.exp (k * X.X u ω) := by
    funext ω; exact key _
  have hi2 : Integrable (fun ω => Real.exp ((k + 2) * X.X u ω) -
        2 * Real.exp ((k + 1) * X.X u ω)) P := h2.1.sub (h1.1.const_mul 2)
  rw [hfun]
  refine ⟨hi2.add h0.1, ?_⟩
  rw [integral_add hi2 h0.1,
    integral_sub h2.1 (h1.1.const_mul 2), integral_const_mul, h0.2, h1.2, h2.2]
  rfl

private lemma stp_psi_bound (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ : ℝ, 0 ≤ θ → X.ψ θ ≤ K * (1 + θ ^ 2) := by
  have hint : Integrable (fun y : ℝ => min 1 (y ^ 2)) X.ν := by
    refine ⟨(by fun_prop : Continuous fun y : ℝ => min 1 (y ^ 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => le_min zero_le_one (sq_nonneg y))]
    exact X.ν_integrable
  set M : ℝ := ∫ y, min 1 (y ^ 2) ∂X.ν with hMdef
  have hM : 0 ≤ M := integral_nonneg fun y => le_min zero_le_one (sq_nonneg y)
  refine ⟨|X.c| + X.σ ^ 2 / 2 + M, by positivity, fun θ hθ => ?_⟩
  have hb : ∀ y ∈ Iio (0 : ℝ),
      Real.exp (θ * y) - 1 - θ * y * (Ioo (-1 : ℝ) 1).indicator 1 y ≤ θ ^ 2 * min 1 (y ^ 2) := by
    intro y hy
    rw [mem_Iio] at hy
    have hx : θ * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ hy.le
    have hexp1 : Real.exp (θ * y) ≤ 1 := Real.exp_le_one_iff.mpr hx
    by_cases h1 : -1 < y
    · have hmem : y ∈ Ioo (-1 : ℝ) 1 := ⟨h1, by linarith⟩
      rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
      have hy2 : y ^ 2 ≤ 1 := by nlinarith
      rw [min_eq_right hy2]
      have : Real.exp (θ * y) - 1 - θ * y ≤ (θ * y) ^ 2 := by
        by_cases hs : |θ * y| ≤ 1
        · exact (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)).2
        · push Not at hs
          rw [abs_of_nonpos hx] at hs
          nlinarith
      calc _ ≤ (θ * y) ^ 2 := this
        _ = θ ^ 2 * y ^ 2 := by ring
    · push Not at h1
      have hnm : y ∉ Ioo (-1 : ℝ) 1 := fun h => by linarith [h.1]
      rw [indicator_of_notMem hnm, mul_zero, sub_zero]
      have : 0 ≤ θ ^ 2 * min 1 (y ^ 2) :=
        mul_nonneg (sq_nonneg θ) (le_min zero_le_one (sq_nonneg y))
      linarith
  have hgi : IntegrableOn (fun y => θ ^ 2 * min 1 (y ^ 2)) (Iio 0) X.ν :=
    (hint.const_mul _).integrableOn
  have hI : ∫ y in Iio (0 : ℝ),
      (Real.exp (θ * y) - 1 - θ * y * (Ioo (-1 : ℝ) 1).indicator 1 y) ∂X.ν ≤ θ ^ 2 * M := by
    calc _ ≤ ∫ y in Iio (0 : ℝ), θ ^ 2 * min 1 (y ^ 2) ∂X.ν := by
          by_cases hfi : IntegrableOn (fun y =>
              Real.exp (θ * y) - 1 - θ * y * (Ioo (-1 : ℝ) 1).indicator 1 y) (Iio 0) X.ν
          · exact setIntegral_mono_on hfi hgi measurableSet_Iio hb
          · rw [integral_undef hfi]
            exact setIntegral_nonneg measurableSet_Iio fun y _ =>
              mul_nonneg (sq_nonneg θ) (le_min zero_le_one (sq_nonneg y))
      _ ≤ ∫ y, θ ^ 2 * min 1 (y ^ 2) ∂X.ν :=
          setIntegral_le_integral (hint.const_mul _)
            (ae_of_all _ fun y => mul_nonneg (sq_nonneg θ) (le_min zero_le_one (sq_nonneg y)))
      _ = θ ^ 2 * M := integral_const_mul _ _
  have hψ : X.ψ θ = X.c * θ + X.σ ^ 2 * θ ^ 2 / 2 + ∫ y in Iio (0 : ℝ),
      (Real.exp (θ * y) - 1 - θ * y * (Ioo (-1 : ℝ) 1).indicator 1 y) ∂X.ν := rfl
  rw [hψ]
  have h1 : X.c * θ ≤ |X.c| * (1 + θ ^ 2) := by
    have : θ ≤ 1 + θ ^ 2 := by nlinarith [sq_nonneg (θ - 1)]
    calc X.c * θ ≤ |X.c| * θ := mul_le_mul_of_nonneg_right (le_abs_self _) hθ
      _ ≤ |X.c| * (1 + θ ^ 2) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  nlinarith [sq_nonneg X.σ, sq_nonneg θ, mul_nonneg hM (sq_nonneg θ)]

private lemma stp_amgm (a δ : ℝ) (hδ : 0 < δ) : |a| ≤ a ^ 2 / (2 * δ) + δ / 2 := by
  have h : 2 * δ * |a| ≤ a ^ 2 + δ ^ 2 := by
    nlinarith [sq_nonneg (|a| - δ), sq_abs a, abs_nonneg a]
  have : a ^ 2 / (2 * δ) + δ / 2 = (a ^ 2 + δ ^ 2) / (2 * δ) := by field_simp
  rw [this, le_div_iff₀ (by positivity)]
  linarith

private lemma stp_gap {r₁ x : ℝ} (hr : 0 < r₁) (hx : r₁ < |x|) :
    (1 - Real.exp (-r₁)) ^ 2 ≤ (Real.exp x - 1) ^ 2 := by
  have h2 : -r₁ + 1 ≤ Real.exp (-r₁) := Real.add_one_le_exp _
  have h4 : Real.exp (-r₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hd : 0 ≤ 1 - Real.exp (-r₁) := by linarith
  have key : 1 - Real.exp (-r₁) ≤ |Real.exp x - 1| := by
    rcases lt_abs.mp hx with h | h
    · have h1 : r₁ + 1 ≤ Real.exp r₁ := Real.add_one_le_exp r₁
      have h3 : Real.exp r₁ < Real.exp x := Real.exp_lt_exp.mpr h
      rw [abs_of_pos (by linarith)]
      linarith
    · have h3 : Real.exp x < Real.exp (-r₁) := Real.exp_lt_exp.mpr (by linarith)
      rw [abs_of_neg (by linarith)]
      linarith
  calc (1 - Real.exp (-r₁)) ^ 2 ≤ |Real.exp x - 1| ^ 2 := pow_le_pow_left₀ hd key 2
    _ = (Real.exp x - 1) ^ 2 := sq_abs _

private lemma stp_step (X : SpectrallyNegativeLevy P 𝓕) {s t : ℝ≥0} (hst : s < t) {W : Ω → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hWm : ∀ r' : ℝ≥0, s < r' → Measurable[𝓕 r'] W)
    (hWb : ∀ ω, |W ω| ≤ B) {m : ℝ} (hm : 0 ≤ m) :
    ∫ ω, W ω * Real.exp (m * (X.X t ω - X.X s ω)) ∂P =
      (∫ ω, W ω ∂P) * Real.exp (((t : ℝ) - s) * X.ψ m) := by
  have : IsProbabilityMeasure P := X.isProbability
  have hWmeas : Measurable W := (hWm t hst).mono (𝓕.le t) le_rfl
  have hWint : Integrable W P :=
    (integrable_const B).mono' hWmeas.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb ω)

  have hfac : ∀ r : ℝ≥0, s < r → r < t →
      ∫ ω, W ω * Real.exp (m * (X.X t ω - X.X s ω)) ∂P =
        (∫ ω, W ω * Real.exp (m * (X.X r ω - X.X s ω)) ∂P) *
          Real.exp (((t : ℝ) - r) * X.ψ m) := by
    intro r hsr hrt
    set A : Ω → ℝ := fun ω => W ω * Real.exp (m * (X.X r ω - X.X s ω)) with hA
    set Y : Ω → ℝ := fun ω => Real.exp (m * (X.X t ω - X.X r ω)) with hY
    have hAm : Measurable[𝓕 r] A :=
      (hWm r hsr).mul (Real.measurable_exp.comp (measurable_const.mul
        ((X.adapted r).sub ((X.adapted s).mono (𝓕.mono hsr.le) le_rfl))))
    have hAeq : (fun ω => W ω * Real.exp (m * (X.X t ω - X.X s ω))) = A * Y := by
      funext ω
      simp only [Pi.mul_apply, A, Y]
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hind := (X.indepIncrements r t hrt.le).symm
    have hYc : MeasurableSpace.comap Y inferInstance ≤
        MeasurableSpace.comap (fun ω => X.X t ω - X.X r ω) inferInstance := by
      have : Y = (fun u => Real.exp (m * u)) ∘ (fun ω => X.X t ω - X.X r ω) := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)).comap_le
    have hiF : IndepFun A Y P :=
      (IndepFun_iff_Indep A Y P).mpr
        (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hAm.comap_le) hYc)
    have hmul := hiF.integral_mul_eq_mul_integral
      ((hAm.mono (𝓕.le r) le_rfl).aestronglyMeasurable)
      ((Real.measurable_exp.comp (measurable_const.mul
        ((stp_Xm X t).sub (stp_Xm X r)))).aestronglyMeasurable)
    rw [hAeq, hmul, (stp_incr X hrt.le hm).2]

  have herr : ∀ r : ℝ≥0, s < r → ∀ δ : ℝ, 0 < δ →
      |∫ ω, W ω * Real.exp (m * (X.X r ω - X.X s ω)) ∂P - ∫ ω, W ω ∂P| ≤
        B * ((Real.exp (((r : ℝ) - s) * X.ψ (2 * m)) - 2 * Real.exp (((r : ℝ) - s) * X.ψ m) + 1)
          / (2 * δ) + δ / 2) := by
    intro r hsr δ hδ
    have hi1 : Integrable (fun ω => W ω * Real.exp (m * (X.X r ω - X.X s ω))) P :=
      (stp_incr X hsr.le hm).1.bdd_mul hWmeas.aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb ω)
    have hsq := stp_sq X hsr.le hm
    rw [← integral_sub hi1 hWint]
    have hg : Integrable (fun ω => B * ((Real.exp (m * (X.X r ω - X.X s ω)) - 1) ^ 2 / (2 * δ)
        + δ / 2)) P :=
      ((hsq.1.div_const _).add (integrable_const _)).const_mul B
    have hle := norm_integral_le_of_norm_le
      (f := fun ω => W ω * Real.exp (m * (X.X r ω - X.X s ω)) - W ω) hg (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, show W ω * Real.exp (m * (X.X r ω - X.X s ω)) - W ω =
        W ω * (Real.exp (m * (X.X r ω - X.X s ω)) - 1) by ring, abs_mul]
      exact mul_le_mul (hWb ω) (stp_amgm _ δ hδ) (abs_nonneg _) hB)
    rw [Real.norm_eq_abs] at hle
    refine hle.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hsq.1.div_const _) (integrable_const _),
      integral_div, hsq.2]
    simp

  apply eq_of_forall_dist_le
  intro η hη
  rw [Real.dist_eq]
  set E₀ : ℝ := Real.exp (((t : ℝ) - s) * |X.ψ m|) with hE₀
  have hE₀p : 0 < E₀ := Real.exp_pos _
  set δ : ℝ := η / (2 * (B * E₀ + 1)) with hδdef
  have hden : 0 < 2 * (B * E₀ + 1) := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have hδη : B * E₀ * δ ≤ η / 2 := by
    have : δ * (2 * (B * E₀ + 1)) = η := div_mul_cancel₀ η hden.ne'
    nlinarith
  set f : ℝ → ℝ := fun ρ =>
    B * ((Real.exp ((ρ - s) * X.ψ (2 * m)) - 2 * Real.exp ((ρ - s) * X.ψ m) + 1) / (2 * δ)) * E₀
      + B * |Real.exp (((t : ℝ) - ρ) * X.ψ m) - Real.exp (((t : ℝ) - s) * X.ψ m)| with hf
  have hfc : Continuous f := by
    simp only [hf]
    fun_prop
  have hf0 : f s = 0 := by simp [hf]; norm_num
  have hst' : (s : ℝ) < t := hst
  have h1 : ∀ᶠ ρ in 𝓝[>] (s : ℝ), f ρ < η / 2 := by
    have ht := hfc.continuousAt (x := (s : ℝ))
    rw [ContinuousAt, hf0] at ht
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] (s : ℝ), ρ < (t : ℝ) :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hst')
  have h3 : ∀ᶠ ρ in 𝓝[>] (s : ℝ), (s : ℝ) < ρ := self_mem_nhdsWithin
  obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := (h1.and (h2.and h3)).exists
  have hρ0 : 0 ≤ ρ := le_trans s.coe_nonneg hρ3.le
  set r : ℝ≥0 := ⟨ρ, hρ0⟩ with hr
  have hrρ : (r : ℝ) = ρ := rfl
  have hsr : s < r := by rw [← NNReal.coe_lt_coe, hrρ]; exact hρ3
  have hrt : r < t := by rw [← NNReal.coe_lt_coe, hrρ]; exact hρ2
  rw [hfac r hsr hrt]
  have he := herr r hsr δ hδ
  rw [hrρ] at he ⊢
  set φ := ∫ ω, W ω * Real.exp (m * (X.X r ω - X.X s ω)) ∂P
  set I := ∫ ω, W ω ∂P
  have hIB : |I| ≤ B := by
    have := norm_integral_le_of_norm_le (integrable_const B)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb ω) (μ := P) (f := W)
    simpa using this
  have hE1 : Real.exp (((t : ℝ) - ρ) * X.ψ m) ≤ E₀ := by
    apply Real.exp_le_exp.mpr
    calc ((t : ℝ) - ρ) * X.ψ m ≤ ((t : ℝ) - ρ) * |X.ψ m| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
      _ ≤ ((t : ℝ) - s) * |X.ψ m| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have key : φ * Real.exp (((t : ℝ) - ρ) * X.ψ m) - I * Real.exp (((t : ℝ) - s) * X.ψ m) =
      (φ - I) * Real.exp (((t : ℝ) - ρ) * X.ψ m) +
        I * (Real.exp (((t : ℝ) - ρ) * X.ψ m) - Real.exp (((t : ℝ) - s) * X.ψ m)) := by ring
  rw [key]
  have hQnn : 0 ≤ B * ((Real.exp ((ρ - s) * X.ψ (2 * m)) - 2 * Real.exp ((ρ - s) * X.ψ m) + 1)
      / (2 * δ) + δ / 2) := le_trans (abs_nonneg _) he
  calc _ ≤ |(φ - I) * Real.exp (((t : ℝ) - ρ) * X.ψ m)| +
        |I * (Real.exp (((t : ℝ) - ρ) * X.ψ m) - Real.exp (((t : ℝ) - s) * X.ψ m))| := abs_add_le _ _
    _ = |φ - I| * Real.exp (((t : ℝ) - ρ) * X.ψ m) +
        |I| * |Real.exp (((t : ℝ) - ρ) * X.ψ m) - Real.exp (((t : ℝ) - s) * X.ψ m)| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ B * ((Real.exp ((ρ - s) * X.ψ (2 * m)) - 2 * Real.exp ((ρ - s) * X.ψ m) + 1)
          / (2 * δ) + δ / 2) * E₀ +
        B * |Real.exp (((t : ℝ) - ρ) * X.ψ m) - Real.exp (((t : ℝ) - s) * X.ψ m)| :=
          add_le_add (mul_le_mul he hE1 (Real.exp_pos _).le hQnn)
            (mul_le_mul_of_nonneg_right hIB (abs_nonneg _))
    _ = f ρ + B * E₀ * δ / 2 := by simp only [hf]; ring
    _ ≤ η := by linarith

private lemma stp_P1 (X : SpectrallyNegativeLevy P 𝓕) {q C ε r r₁ c₁ : ℝ} (hε : 0 < ε)
    (hr₁r : r₁ ≤ r) (hr₁1 : r₁ ≤ 1) (hc₁ : 0 ≤ c₁)
    (hgap : ∀ x : ℝ, r₁ < |x| → 1 ≤ c₁ * (Real.exp x - 1) ^ 2)
    {N : ℕ} (a : Fin (N + 1) → ℝ)
    (hL : ∀ y : ℝ, -r ≤ y → y ≤ C + r → expSumL X q a y ≤ ε) {z : ℝ} (hz0 : 0 ≤ z) (hzC : z ≤ C)
    (x : ℝ) :
    expSumL X q a (z + x) ≤ ε + c₁ * ((∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * (C + 1))) * (Real.exp (0 * x) * (Real.exp x - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * x) * (Real.exp x - 1) ^ 2)) := by
  set K₀ := ∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| *
    Real.exp (((k : ℕ) : ℝ) * (C + 1)) with hK₀
  set S := ∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) *
    (Real.exp (((k : ℕ) : ℝ) * x) * (Real.exp x - 1) ^ 2) with hS
  have hK0 : 0 ≤ K₀ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have he0 : Real.exp (0 * x) = 1 := by simp
  rw [he0, one_mul]
  have hP : 0 ≤ K₀ * (Real.exp x - 1) ^ 2 := mul_nonneg hK0 (sq_nonneg _)
  have habs : ∀ y, expSumL X q a y ≤ ∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| *
      Real.exp (((k : ℕ) : ℝ) * y) := by
    intro y; unfold expSumL
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  by_cases hx : |x| ≤ r₁
  · obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    have hy := hL (z + x) (by linarith) (by linarith)
    have : 0 ≤ c₁ * (K₀ * (Real.exp x - 1) ^ 2 + S) := mul_nonneg hc₁ (add_nonneg hP hS0)
    linarith
  · push Not at hx
    have hg := hgap x hx
    rw [mul_add]
    by_cases hx1 : x ≤ 1
    · have h1 : expSumL X q a (z + x) ≤ K₀ := (habs _).trans (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) (abs_nonneg _))
      have h2 : K₀ ≤ c₁ * (K₀ * (Real.exp x - 1) ^ 2) := by
        calc K₀ = K₀ * 1 := (mul_one _).symm
          _ ≤ K₀ * (c₁ * (Real.exp x - 1) ^ 2) := mul_le_mul_of_nonneg_left hg hK0
          _ = c₁ * (K₀ * (Real.exp x - 1) ^ 2) := by ring
      have h3 : 0 ≤ c₁ * S := mul_nonneg hc₁ hS0
      linarith
    · push Not at hx1
      have h1 : expSumL X q a (z + x) ≤ c₁ * S := by
        refine (habs _).trans ?_
        rw [hS, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hk : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
        have e1 : Real.exp (((k : ℕ) : ℝ) * (z + x)) ≤
            Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        calc |a k * (X.ψ ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * (z + x))
            ≤ |a k * (X.ψ ((k : ℕ) : ℝ) - q)| *
                (Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x)) :=
              mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
          _ = |a k * (X.ψ ((k : ℕ) : ℝ) - q)| *
                (Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x)) * 1 := (mul_one _).symm
          _ ≤ |a k * (X.ψ ((k : ℕ) : ℝ) - q)| *
                (Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x)) *
                (c₁ * (Real.exp x - 1) ^ 2) := mul_le_mul_of_nonneg_left hg (by positivity)
          _ = c₁ * (|a k * (X.ψ ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) *
                (Real.exp (((k : ℕ) : ℝ) * x) * (Real.exp x - 1) ^ 2)) := by ring
      have := mul_nonneg hc₁ hP
      linarith

private noncomputable def stpQ (X : SpectrallyNegativeLevy P 𝓕) (k u : ℝ) : ℝ :=
  Real.exp (u * X.ψ (k + 2)) - 2 * Real.exp (u * X.ψ (k + 1)) + Real.exp (u * X.ψ k)

private lemma stp_M (X : SpectrallyNegativeLevy P 𝓕) {q C ε r r₁ c₁ : ℝ} (hε : 0 < ε)
    (hr₁r : r₁ ≤ r) (hr₁1 : r₁ ≤ 1) (hc₁ : 0 ≤ c₁)
    (hgap : ∀ x : ℝ, r₁ < |x| → 1 ≤ c₁ * (Real.exp x - 1) ^ 2)
    {N : ℕ} (a : Fin (N + 1) → ℝ)
    (hL : ∀ y : ℝ, -r ≤ y → y ≤ C + r → expSumL X q a y ≤ ε) {z : ℝ} (hz0 : 0 ≤ z) (hzC : z ≤ C)
    (u : ℝ≥0) :
    ∑ k : Fin (N + 1), a k * (X.ψ ((k : ℕ) : ℝ) - q) * Real.exp (((k : ℕ) : ℝ) * z) *
        Real.exp ((u : ℝ) * X.ψ ((k : ℕ) : ℝ)) ≤
      ε + c₁ * ((∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * (C + 1))) * stpQ X 0 u +
      ∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) *
        stpQ X ((k : ℕ) : ℝ) u) := by
  have : IsProbabilityMeasure P := X.isProbability
  set K₀ := ∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| *
    Real.exp (((k : ℕ) : ℝ) * (C + 1)) with hK₀
  have hlhs_int : ∀ k : Fin (N + 1), Integrable (fun ω => a k * (X.ψ ((k : ℕ) : ℝ) - q) *
      Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (((k : ℕ) : ℝ) * X.X u ω)) P :=
    fun k => (X.laplace u _ (Nat.cast_nonneg _)).1.const_mul _
  have hfun : (fun ω => expSumL X q a (z + X.X u ω)) = fun ω => ∑ k : Fin (N + 1),
      a k * (X.ψ ((k : ℕ) : ℝ) - q) * Real.exp (((k : ℕ) : ℝ) * z) *
        Real.exp (((k : ℕ) : ℝ) * X.X u ω) := by
    funext ω; unfold expSumL
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, Real.exp_add]; ring
  have hLint : Integrable (fun ω => expSumL X q a (z + X.X u ω)) P := by
    rw [hfun]; exact integrable_finsetSum _ fun k _ => hlhs_int k
  have hL1 : ∫ ω, expSumL X q a (z + X.X u ω) ∂P =
      ∑ k : Fin (N + 1), a k * (X.ψ ((k : ℕ) : ℝ) - q) * Real.exp (((k : ℕ) : ℝ) * z) *
        Real.exp ((u : ℝ) * X.ψ ((k : ℕ) : ℝ)) := by
    rw [hfun, integral_finsetSum _ (fun k _ => hlhs_int k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, (X.laplace u _ (Nat.cast_nonneg _)).2]
    rfl
  have hpw0 := stp_pw X u (le_refl (0 : ℝ))
  have hpwk : ∀ k : Fin (N + 1), _ := fun k => stp_pw X u (Nat.cast_nonneg (α := ℝ) (k : ℕ))
  have hSint : Integrable (fun ω => ∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| *
      Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * X.X u ω) * (Real.exp (X.X u ω) - 1) ^ 2)) P :=
    integrable_finsetSum _ fun k _ => (hpwk k).1.const_mul _
  have hK0int : Integrable (fun ω => K₀ *
      (Real.exp (0 * X.X u ω) * (Real.exp (X.X u ω) - 1) ^ 2)) P := hpw0.1.const_mul _
  have hin : Integrable (fun ω => K₀ * (Real.exp (0 * X.X u ω) * (Real.exp (X.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * X.X u ω) * (Real.exp (X.X u ω) - 1) ^ 2)) P :=
    hK0int.add hSint
  have hin2 : Integrable (fun ω => c₁ * (K₀ *
      (Real.exp (0 * X.X u ω) * (Real.exp (X.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * X.X u ω) * (Real.exp (X.X u ω) - 1) ^ 2))) P :=
    hin.const_mul _
  have hRint : Integrable (fun ω => ε + c₁ * (K₀ *
      (Real.exp (0 * X.X u ω) * (Real.exp (X.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * X.X u ω) * (Real.exp (X.X u ω) - 1) ^ 2))) P :=
    (integrable_const ε).add hin2
  rw [← hL1]
  refine (integral_mono hLint hRint fun ω =>
    stp_P1 X hε hr₁r hr₁1 hc₁ hgap a hL hz0 hzC (X.X u ω)).trans (le_of_eq ?_)
  rw [integral_add (integrable_const ε) hin2, integral_const_mul, integral_add hK0int hSint,
    integral_const_mul, hpw0.2, integral_finsetSum _ (fun k _ => (hpwk k).1.const_mul _)]
  simp only [integral_const_mul, (hpwk _).2]
  simp [stpQ]

private lemma stp_MV (X : SpectrallyNegativeLevy P 𝓕) {q ε h₁ : ℝ} (hq : 0 < q) (hε : 0 < ε)
    {N : ℕ} (a : Fin (N + 1) → ℝ) (δ : ℝ → ℝ) {z : ℝ}
    (hM : ∀ u : ℝ≥0, ∑ k : Fin (N + 1), a k * (X.ψ ((k : ℕ) : ℝ) - q) *
      Real.exp (((k : ℕ) : ℝ) * z) * Real.exp ((u : ℝ) * X.ψ ((k : ℕ) : ℝ)) ≤ ε + δ u)
    (hδ : ∀ u : ℝ, 0 < u → u < h₁ → |δ u| ≤ ε / 2) {h : ℝ} (hh : 0 < h) (hh1 : h < h₁) :
    Real.exp (-(q * h)) * ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
        Real.exp (h * X.ψ ((k : ℕ) : ℝ)) - expSum a z ≤ h * (3 / 2 * ε) := by
  set F : ℝ → ℝ := fun u => ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
    Real.exp (u * (X.ψ ((k : ℕ) : ℝ) - q)) with hF
  set F' : ℝ → ℝ := fun u => ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
    (Real.exp (u * (X.ψ ((k : ℕ) : ℝ) - q)) * (X.ψ ((k : ℕ) : ℝ) - q)) with hF'
  have hd : ∀ u, HasDerivAt F (F' u) u := by
    intro u
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), HasDerivAt
        (fun u : ℝ => a k * Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (u * (X.ψ ((k : ℕ) : ℝ) - q)))
        (a k * Real.exp (((k : ℕ) : ℝ) * z) *
          (Real.exp (u * (X.ψ ((k : ℕ) : ℝ) - q)) * (X.ψ ((k : ℕ) : ℝ) - q))) u := by
      intro k _
      have h1 : HasDerivAt (fun u : ℝ => u * (X.ψ ((k : ℕ) : ℝ) - q))
          (1 * (X.ψ ((k : ℕ) : ℝ) - q)) u := (hasDerivAt_id' u).mul_const _
      have h2 := (h1.exp).const_mul (a k * Real.exp (((k : ℕ) : ℝ) * z))
      rw [one_mul] at h2
      exact h2
    exact HasDerivAt.fun_sum hk
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope F F' hh
    (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => hd u)
  have hFh : F h = Real.exp (-(q * h)) * ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
        Real.exp (h * X.ψ ((k : ℕ) : ℝ)) := by
    simp only [hF]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show h * (X.ψ ((k : ℕ) : ℝ) - q) = h * X.ψ ((k : ℕ) : ℝ) + -(q * h) by ring, Real.exp_add]
    ring
  have hF0 : F 0 = expSum a z := by
    simp only [hF, expSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hF'ξ : F' ξ = Real.exp (-(q * ξ)) * ∑ k : Fin (N + 1), a k * (X.ψ ((k : ℕ) : ℝ) - q) *
      Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (ξ * X.ψ ((k : ℕ) : ℝ)) := by
    simp only [hF']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ξ * (X.ψ ((k : ℕ) : ℝ) - q) = ξ * X.ψ ((k : ℕ) : ℝ) + -(q * ξ) by ring, Real.exp_add]
    ring
  have hbound : F' ξ ≤ 3 / 2 * ε := by
    rw [hF'ξ]
    have h1 := hM ⟨ξ, hξ.1.le⟩
    have h2 := hδ ξ hξ.1 (hξ.2.trans hh1)
    have hnn : 0 ≤ ε + δ ξ := by linarith [neg_abs_le (δ ξ)]
    have hexp : Real.exp (-(q * ξ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hξ.1])
    calc _ ≤ Real.exp (-(q * ξ)) * (ε + δ ξ) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ ε + δ ξ := mul_le_of_le_one_left hnn hexp
      _ ≤ 3 / 2 * ε := by linarith [le_abs_self (δ ξ)]
  have hdiff : F h - F 0 = h * F' ξ := by
    rw [hξeq, sub_zero]; field_simp
  calc _ = F h - F 0 := by rw [hFh, hF0]
    _ = h * F' ξ := hdiff
    _ ≤ h * (3 / 2 * ε) := mul_le_mul_of_nonneg_left hbound hh.le

private lemma stp_T {C s₁ : ℝ} {N : ℕ} (a : Fin (N + 1) → ℝ) {z x θ : ℝ} (hz0 : 0 ≤ z)
    (hzC : z ≤ C) (hθ : 0 ≤ θ) :
    |linExt (expSum a) (C + 1) s₁ (z + x) - expSum a (z + x)| ≤
      (|expSum a (C + 1)| + |s₁| + ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C)) *
        Real.exp (-θ) * Real.exp (((N : ℝ) + 1 + θ) * x) := by
  set S := ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hBt : 0 ≤ |expSum a (C + 1)| + |s₁| + S := by positivity
  unfold linExt
  split_ifs with hle
  · simp only [sub_self, abs_zero]; positivity
  · push Not at hle
    have hx : 1 < x := by linarith
    set m : ℝ := (N : ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith
    have hemx : 1 ≤ Real.exp (m * x) := Real.one_le_exp (by nlinarith)
    have hxle : x ≤ Real.exp (m * x) := by
      have := Real.add_one_le_exp (m * x); nlinarith
    have hg : |expSum a (z + x)| ≤ S * Real.exp (m * x) := by
      unfold expSum
      calc |∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * (z + x))|
          ≤ ∑ k : Fin (N + 1), |a k * Real.exp (((k : ℕ) : ℝ) * (z + x))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (m * x) :=
            Finset.sum_le_sum fun k _ => by
              rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
              have hkN : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp k.2
              nlinarith
        _ = S * Real.exp (m * x) := by rw [hS, Finset.sum_mul]
    have hmid : |s₁ * (z + x - (C + 1))| ≤ |s₁| * Real.exp (m * x) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_pos (by linarith)]
      linarith
    have hA : |expSum a (C + 1)| ≤ |expSum a (C + 1)| * Real.exp (m * x) := by
      nlinarith [abs_nonneg (expSum a (C + 1))]
    have htri : |expSum a (C + 1) + s₁ * (z + x - (C + 1)) - expSum a (z + x)| ≤
        |expSum a (C + 1)| + |s₁ * (z + x - (C + 1))| + |expSum a (z + x)| := by
      apply abs_le.mpr
      constructor
      · linarith [neg_abs_le (expSum a (C + 1)), neg_abs_le (s₁ * (z + x - (C + 1))),
          le_abs_self (expSum a (z + x))]
      · linarith [le_abs_self (expSum a (C + 1)), le_abs_self (s₁ * (z + x - (C + 1))),
          neg_abs_le (expSum a (z + x))]
    have hshift : Real.exp (m * x) ≤ Real.exp (-θ) * Real.exp ((m + θ) * x) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    calc _ ≤ |expSum a (C + 1)| + |s₁ * (z + x - (C + 1))| + |expSum a (z + x)| := htri
      _ ≤ (|expSum a (C + 1)| + |s₁| + S) * Real.exp (m * x) := by nlinarith
      _ ≤ (|expSum a (C + 1)| + |s₁| + S) * (Real.exp (-θ) * Real.exp ((m + θ) * x)) :=
          mul_le_mul_of_nonneg_left hshift hBt
      _ = _ := by ring

private lemma stp_chernoff {K Bt ε m h : ℝ} (hK : 0 ≤ K) (hBt : 0 ≤ Bt) (hε : 0 < ε)
    (hm : 0 ≤ m) (hh : 0 < h) (hh1 : h ≤ 1)
    (hh2 : h ≤ ε / (48 * (Bt + 1) * Real.exp (K * (1 + 2 * m ^ 2) + 2 * K)))
    {ψv : ℝ} (hψv : ψv ≤ K * (1 + (m + (Real.sqrt h)⁻¹) ^ 2)) :
    Bt * Real.exp (-(Real.sqrt h)⁻¹) * Real.exp (h * ψv) ≤ h * (ε / 2) := by
  set θ := (Real.sqrt h)⁻¹ with hθdef
  have hθ0 : 0 < θ := inv_pos.mpr (Real.sqrt_pos.mpr hh)
  have hθ2 : θ ^ 2 * h = 1 := by
    rw [hθdef, inv_pow, Real.sq_sqrt hh.le]; field_simp
  set K₁ := K * (1 + 2 * m ^ 2) + 2 * K with hK₁
  have hexp1 : h * ψv ≤ K₁ := by
    have hsq : (m + θ) ^ 2 ≤ 2 * m ^ 2 + 2 * θ ^ 2 := by nlinarith [sq_nonneg (m - θ)]
    have hKm : 0 ≤ K * (1 + 2 * m ^ 2) := by positivity
    calc h * ψv ≤ h * (K * (1 + (m + θ) ^ 2)) := mul_le_mul_of_nonneg_left hψv hh.le
      _ ≤ h * (K * (1 + 2 * m ^ 2 + 2 * θ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hK) hh.le
      _ = h * (K * (1 + 2 * m ^ 2)) + 2 * K * (θ ^ 2 * h) := by ring
      _ ≤ K₁ := by
          rw [hθ2]
          nlinarith [mul_le_mul_of_nonneg_right hh1 hKm]
  have hexpθ : Real.exp (-θ) ≤ 24 * h ^ 2 := by
    have h4 := Real.pow_div_factorial_le_exp θ hθ0.le 4
    norm_num [Nat.factorial] at h4
    have hθ4 : h ^ 2 * θ ^ 4 = 1 := by
      rw [show h ^ 2 * θ ^ 4 = (θ ^ 2 * h) ^ 2 by ring, hθ2]; norm_num
    have h1 : 1 ≤ 24 * h ^ 2 * Real.exp θ := by
      calc (1 : ℝ) = 24 * h ^ 2 * (θ ^ 4 / 24) := by rw [← hθ4]; ring
        _ ≤ 24 * h ^ 2 * Real.exp θ := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hE : Real.exp (-θ) * Real.exp θ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-θ) = Real.exp (-θ) * 1 := by ring
      _ ≤ Real.exp (-θ) * (24 * h ^ 2 * Real.exp θ) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 24 * h ^ 2 * (Real.exp (-θ) * Real.exp θ) := by ring
      _ = 24 * h ^ 2 := by rw [hE, mul_one]
  have hden : 0 < 48 * (Bt + 1) * Real.exp K₁ := by positivity
  have hh2' : h * (48 * (Bt + 1) * Real.exp K₁) ≤ ε := (le_div_iff₀ hden).mp hh2
  have heK : 0 < Real.exp K₁ := Real.exp_pos _
  calc Bt * Real.exp (-θ) * Real.exp (h * ψv) ≤ Bt * (24 * h ^ 2) * Real.exp K₁ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexpθ hBt) (Real.exp_le_exp.mpr hexp1)
          (Real.exp_pos _).le (by positivity)
    _ ≤ (Bt + 1) * (24 * h ^ 2) * Real.exp K₁ := by
        have : 0 ≤ 24 * h ^ 2 * Real.exp K₁ := by positivity
        nlinarith
    _ = h * (24 * (Bt + 1) * Real.exp K₁ * h) := by ring
    _ ≤ h * (ε / 2) := mul_le_mul_of_nonneg_left (by nlinarith) hh.le

theorem step_bound (X : SpectrallyNegativeLevy P 𝓕) {q : ℝ} (hq : 0 < q) {C ε r : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hr : 0 < r) {N : ℕ} (a : Fin (N + 1) → ℝ)
    (hL : ∀ y : ℝ, -r ≤ y → y ≤ C + r → expSumL X q a y ≤ ε) (s₁ : ℝ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (s t : ℝ≥0), s < t → (t : ℝ) - s < h₀ →
      ∀ (V Z : Ω → ℝ), (∀ r' : ℝ≥0, s < r' → Measurable[𝓕 r'] V) →
        (∀ r' : ℝ≥0, s < r' → Measurable[𝓕 r'] Z) →
        (∀ ω, V ω = 0 ∨ V ω = 1) → (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ C) →
        Integrable (fun ω => V ω * linExt (expSum a) (C + 1) s₁ (Z ω + (X.X t ω - X.X s ω))) P ∧
        Real.exp (-(q * ((t : ℝ) - s))) *
            ∫ ω, V ω * linExt (expSum a) (C + 1) s₁ (Z ω + (X.X t ω - X.X s ω)) ∂P -
          ∫ ω, V ω * expSum a (Z ω) ∂P ≤ ((t : ℝ) - s) * (2 * ε) := by
  have hPr : IsProbabilityMeasure P := X.isProbability
  obtain ⟨K, hK0, hK⟩ := stp_psi_bound X
  set r₁ : ℝ := min r 1 with hr₁def
  have hr₁0 : 0 < r₁ := lt_min hr one_pos
  have hd0 : 0 < 1 - Real.exp (-r₁) := by
    have := Real.exp_lt_exp.mpr (show -r₁ < 0 by linarith)
    rw [Real.exp_zero] at this; linarith
  set c₁ : ℝ := ((1 - Real.exp (-r₁)) ^ 2)⁻¹ with hc₁def
  have hc₁ : 0 ≤ c₁ := by positivity
  have hgap : ∀ x : ℝ, r₁ < |x| → 1 ≤ c₁ * (Real.exp x - 1) ^ 2 := by
    intro x hx
    have h1 := stp_gap hr₁0 hx
    calc (1 : ℝ) = c₁ * (1 - Real.exp (-r₁)) ^ 2 := by
          rw [hc₁def, inv_mul_cancel₀ (by positivity)]
      _ ≤ c₁ * (Real.exp x - 1) ^ 2 := mul_le_mul_of_nonneg_left h1 hc₁
  set K₀ := ∑ k : Fin (N + 1), |a k * (X.ψ ((k : ℕ) : ℝ) - q)| *
    Real.exp (((k : ℕ) : ℝ) * (C + 1)) with hK₀
  set δf : ℝ → ℝ := fun u => c₁ * (K₀ * stpQ X 0 u + ∑ k : Fin (N + 1),
    |a k * (X.ψ ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) * stpQ X ((k : ℕ) : ℝ) u)
    with hδf
  have hδc : Continuous δf := by simp only [hδf, stpQ]; fun_prop
  have hδ0 : δf 0 = 0 := by
    simp only [hδf, stpQ, zero_mul, Real.exp_zero]; norm_num
  obtain ⟨h₁, hh₁, hh₁'⟩ := Metric.continuousAt_iff.mp hδc.continuousAt (ε / 2) (by linarith)
  have hδb : ∀ u : ℝ, 0 < u → u < h₁ → |δf u| ≤ ε / 2 := by
    intro u hu hu1
    have := hh₁' (x := u) (by rw [Real.dist_eq, sub_zero, abs_of_pos hu]; exact hu1)
    rw [Real.dist_eq, hδ0, sub_zero] at this; exact this.le
  set m : ℝ := (N : ℝ) + 1 with hm
  have hm0 : 0 ≤ m := by positivity
  set Bt : ℝ := |expSum a (C + 1)| + |s₁| +
    ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) with hBt
  have hBt0 : 0 ≤ Bt := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  set h₂ : ℝ := min 1 (ε / (48 * (Bt + 1) * Real.exp (K * (1 + 2 * m ^ 2) + 2 * K))) with hh₂def
  have hh₂ : 0 < h₂ := lt_min one_pos (by positivity)
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, ?_⟩
  intro s t hst hlt V Z hV hZ hV01 hZb
  have hst' : (s : ℝ) < t := hst
  have hh : 0 < (t : ℝ) - s := sub_pos.mpr hst'
  have hh1 : (t : ℝ) - s < h₁ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hh2 : (t : ℝ) - s < h₂ := lt_of_lt_of_le hlt (min_le_right _ _)
  have hVm : Measurable V := (hV t hst).mono (𝓕.le t) le_rfl
  have hZm : Measurable Z := (hZ t hst).mono (𝓕.le t) le_rfl
  have hΔm : Measurable (fun ω => X.X t ω - X.X s ω) := (stp_Xm X t).sub (stp_Xm X s)
  have hGm : Measurable (linExt (expSum a) (C + 1) s₁) := by
    unfold linExt
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      (expSum_contDiff a).continuous.measurable (by fun_prop)
  have hV1 : ∀ ω, |V ω| ≤ 1 := fun ω => by rcases hV01 ω with h | h <;> simp [h]

  have hWm : ∀ k : Fin (N + 1), ∀ r' : ℝ≥0, s < r' →
      Measurable[𝓕 r'] (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) :=
    fun k r' h => (hV r' h).mul (Real.measurable_exp.comp (measurable_const.mul (hZ r' h)))
  have hWb : ∀ k : Fin (N + 1), ∀ ω, |V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)| ≤
      Real.exp (((k : ℕ) : ℝ) * C) := by
    intro k ω
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |V ω| * Real.exp (((k : ℕ) : ℝ) * Z ω) ≤ 1 * Real.exp (((k : ℕ) : ℝ) * C) :=
        mul_le_mul (hV1 ω) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hZb ω).2 (Nat.cast_nonneg _))) (Real.exp_pos _).le
          zero_le_one
      _ = _ := one_mul _
  have hWmeas : ∀ k : Fin (N + 1),
      Measurable (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) :=
    fun k => (hWm k t hst).mono (𝓕.le t) le_rfl
  have hWint : ∀ k : Fin (N + 1),
      Integrable (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) P := fun k =>
    (integrable_const (Real.exp (((k : ℕ) : ℝ) * C))).mono' (hWmeas k).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb k ω)
  have hprod : ∀ k : Fin (N + 1), Integrable (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
      Real.exp (((k : ℕ) : ℝ) * (X.X t ω - X.X s ω))) P := fun k =>
    (stp_incr X hst.le (Nat.cast_nonneg (α := ℝ) (k : ℕ))).1.bdd_mul
      (hWmeas k).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb k ω)
  have hstep : ∀ k : Fin (N + 1), ∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
      Real.exp (((k : ℕ) : ℝ) * (X.X t ω - X.X s ω)) ∂P =
      (∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P) *
        Real.exp (((t : ℝ) - s) * X.ψ ((k : ℕ) : ℝ)) := fun k =>
    stp_step X hst (Real.exp_pos _).le (hWm k) (hWb k) (Nat.cast_nonneg _)

  have hfun1 : (fun ω => V ω * expSum a (Z ω + (X.X t ω - X.X s ω))) = fun ω =>
      ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
        Real.exp (((k : ℕ) : ℝ) * (X.X t ω - X.X s ω))) := by
    funext ω; unfold expSum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, Real.exp_add]; ring
  have hint1 : Integrable (fun ω => V ω * expSum a (Z ω + (X.X t ω - X.X s ω))) P := by
    rw [hfun1]; exact integrable_finsetSum _ fun k _ => (hprod k).const_mul _
  have hE1 : ∫ ω, V ω * expSum a (Z ω + (X.X t ω - X.X s ω)) ∂P =
      ∑ k : Fin (N + 1), a k * ((∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P) *
        Real.exp (((t : ℝ) - s) * X.ψ ((k : ℕ) : ℝ))) := by
    rw [hfun1, integral_finsetSum _ (fun k _ => (hprod k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, hstep k]
  have hfun2 : (fun ω => V ω * expSum a (Z ω)) = fun ω =>
      ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) := by
    funext ω; unfold expSum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hE2 : ∫ ω, V ω * expSum a (Z ω) ∂P =
      ∑ k : Fin (N + 1), a k * ∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P := by
    rw [hfun2, integral_finsetSum _ (fun k _ => (hWint k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
  have hfun3 : (fun ω => V ω * (Real.exp (-(q * ((t : ℝ) - s))) * ∑ k : Fin (N + 1),
      a k * Real.exp (((k : ℕ) : ℝ) * Z ω) * Real.exp (((t : ℝ) - s) * X.ψ ((k : ℕ) : ℝ)) -
        expSum a (Z ω))) = fun ω => Real.exp (-(q * ((t : ℝ) - s))) * ∑ k : Fin (N + 1),
      (a k * Real.exp (((t : ℝ) - s) * X.ψ ((k : ℕ) : ℝ))) *
        (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) -
      ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) := by
    funext ω; unfold expSum
    simp only [mul_sub, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
  have hint3a : Integrable (fun ω => Real.exp (-(q * ((t : ℝ) - s))) * ∑ k : Fin (N + 1),
      (a k * Real.exp (((t : ℝ) - s) * X.ψ ((k : ℕ) : ℝ))) *
        (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω))) P :=
    (integrable_finsetSum _ fun k _ => (hWint k).const_mul _).const_mul _
  have hint3b : Integrable (fun ω =>
      ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω))) P :=
    integrable_finsetSum _ fun k _ => (hWint k).const_mul _
  have hint3 : Integrable (fun ω => V ω * (Real.exp (-(q * ((t : ℝ) - s))) * ∑ k : Fin (N + 1),
      a k * Real.exp (((k : ℕ) : ℝ) * Z ω) * Real.exp (((t : ℝ) - s) * X.ψ ((k : ℕ) : ℝ)) -
        expSum a (Z ω))) P := by
    rw [hfun3]; exact hint3a.sub hint3b
  have hE3 : ∫ ω, V ω * (Real.exp (-(q * ((t : ℝ) - s))) * ∑ k : Fin (N + 1),
      a k * Real.exp (((k : ℕ) : ℝ) * Z ω) * Real.exp (((t : ℝ) - s) * X.ψ ((k : ℕ) : ℝ)) -
        expSum a (Z ω)) ∂P =
      Real.exp (-(q * ((t : ℝ) - s))) * ∑ k : Fin (N + 1),
        a k * ((∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P) *
          Real.exp (((t : ℝ) - s) * X.ψ ((k : ℕ) : ℝ))) -
      ∑ k : Fin (N + 1), a k * ∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P := by
    rw [hfun3, integral_sub hint3a hint3b, integral_const_mul,
      integral_finsetSum _ (fun k _ => (hWint k).const_mul _),
      integral_finsetSum _ (fun k _ => (hWint k).const_mul _)]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
  have hmain : ∫ ω, V ω * (Real.exp (-(q * ((t : ℝ) - s))) * ∑ k : Fin (N + 1),
      a k * Real.exp (((k : ℕ) : ℝ) * Z ω) * Real.exp (((t : ℝ) - s) * X.ψ ((k : ℕ) : ℝ)) -
        expSum a (Z ω)) ∂P ≤ ((t : ℝ) - s) * (3 / 2 * ε) := by
    have hpt : ∀ ω, V ω * (Real.exp (-(q * ((t : ℝ) - s))) * ∑ k : Fin (N + 1),
        a k * Real.exp (((k : ℕ) : ℝ) * Z ω) * Real.exp (((t : ℝ) - s) * X.ψ ((k : ℕ) : ℝ)) -
          expSum a (Z ω)) ≤ ((t : ℝ) - s) * (3 / 2 * ε) := by
      intro ω
      rcases hV01 ω with h0 | h1
      · rw [h0, zero_mul]; positivity
      · rw [h1, one_mul]
        exact stp_MV X hq hε a δf (fun u => stp_M X hε (min_le_left r 1) (min_le_right r 1) hc₁
          hgap a hL (hZb ω).1 (hZb ω).2 u) hδb hh hh1
    calc _ ≤ ∫ ω, ((t : ℝ) - s) * (3 / 2 * ε) ∂P := integral_mono hint3 (integrable_const _) hpt
      _ = _ := by simp

  set θ : ℝ := (Real.sqrt ((t : ℝ) - s))⁻¹ with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hTb : ∀ θ' : ℝ, 0 ≤ θ' → ∀ ω, |V ω * (linExt (expSum a) (C + 1) s₁
      (Z ω + (X.X t ω - X.X s ω)) - expSum a (Z ω + (X.X t ω - X.X s ω)))| ≤
      Bt * Real.exp (-θ') * Real.exp ((m + θ') * (X.X t ω - X.X s ω)) := by
    intro θ' hθ' ω
    rw [abs_mul]
    calc _ ≤ 1 * (Bt * Real.exp (-θ') * Real.exp ((m + θ') * (X.X t ω - X.X s ω))) :=
          mul_le_mul (hV1 ω) (stp_T a (hZb ω).1 (hZb ω).2 hθ') (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hTm : Measurable (fun ω => V ω * (linExt (expSum a) (C + 1) s₁
      (Z ω + (X.X t ω - X.X s ω)) - expSum a (Z ω + (X.X t ω - X.X s ω)))) :=
    hVm.mul ((hGm.comp (hZm.add hΔm)).sub
      ((expSum_contDiff a).continuous.measurable.comp (hZm.add hΔm)))
  have hTint : Integrable (fun ω => V ω * (linExt (expSum a) (C + 1) s₁
      (Z ω + (X.X t ω - X.X s ω)) - expSum a (Z ω + (X.X t ω - X.X s ω)))) P :=
    ((stp_incr X hst.le (show 0 ≤ m + 0 by linarith)).1.const_mul (Bt * Real.exp (-0))).mono'
      hTm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hTb 0 le_rfl ω)
  have hTle : ∫ ω, V ω * (linExt (expSum a) (C + 1) s₁
      (Z ω + (X.X t ω - X.X s ω)) - expSum a (Z ω + (X.X t ω - X.X s ω))) ∂P ≤
      Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * X.ψ (m + θ)) := by
    have hi := stp_incr X hst.le (show 0 ≤ m + θ by positivity)
    calc _ ≤ ∫ ω, Bt * Real.exp (-θ) * Real.exp ((m + θ) * (X.X t ω - X.X s ω)) ∂P :=
          integral_mono hTint (hi.1.const_mul _) fun ω => (le_abs_self _).trans (hTb θ hθ0 ω)
      _ = _ := by rw [integral_const_mul, hi.2]
  have hchern := stp_chernoff hK0 hBt0 hε hm0 hh (hh2.le.trans (min_le_left _ _))
    (hh2.le.trans (min_le_right _ _)) (hK (m + θ) (by positivity))
  have hfull : (fun ω => V ω * linExt (expSum a) (C + 1) s₁ (Z ω + (X.X t ω - X.X s ω))) =
      fun ω => V ω * expSum a (Z ω + (X.X t ω - X.X s ω)) + V ω * (linExt (expSum a) (C + 1) s₁
        (Z ω + (X.X t ω - X.X s ω)) - expSum a (Z ω + (X.X t ω - X.X s ω))) := by
    funext ω; ring
  refine ⟨by rw [hfull]; exact hint1.add hTint, ?_⟩
  rw [hfull, integral_add hint1 hTint, hE1, hE2]
  have hmain' : Real.exp (-(q * ((t : ℝ) - s))) * ∑ k : Fin (N + 1),
        a k * ((∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P) *
          Real.exp (((t : ℝ) - s) * X.ψ ((k : ℕ) : ℝ))) -
      ∑ k : Fin (N + 1), a k * ∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P ≤
        ((t : ℝ) - s) * (3 / 2 * ε) := by
    rw [← hE3]; exact hmain
  have hBnd0 : 0 ≤ Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * X.ψ (m + θ)) :=
    mul_nonneg (mul_nonneg hBt0 (Real.exp_pos _).le) (Real.exp_pos _).le
  have hexp1 : Real.exp (-(q * ((t : ℝ) - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have htail : Real.exp (-(q * ((t : ℝ) - s))) * ∫ ω, V ω * (linExt (expSum a) (C + 1) s₁
      (Z ω + (X.X t ω - X.X s ω)) - expSum a (Z ω + (X.X t ω - X.X s ω))) ∂P ≤
      ((t : ℝ) - s) * (ε / 2) :=
    calc _ ≤ Real.exp (-(q * ((t : ℝ) - s))) *
          (Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * X.ψ (m + θ))) :=
          mul_le_mul_of_nonneg_left hTle (Real.exp_pos _).le
      _ ≤ Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * X.ψ (m + θ)) :=
          mul_le_of_le_one_left hBnd0 hexp1
      _ ≤ _ := hchern
  rw [mul_add]
  linarith

end AD3
end


section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AD3
open AvramDividend.Classical

namespace GridAux

open ProbabilityTheory

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

private lemma X_measurable (X : SpectrallyNegativeLevy P 𝓕) (t : ℝ≥0) :
    Measurable (X.X t) :=
  (X.adapted t).mono (𝓕.le t) le_rfl

private def DPlus (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  rightLimit D t ω

private def UPlus (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + X.X t ω - DPlus D t ω

private def E_surv (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Set Ω :=
  {ω | (t : ℝ≥0∞) < ruinTime X x D ω}

private lemma D_nonneg {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (t : ℝ≥0) (ω : Ω) :
    0 ≤ D t ω := by
  rw [← hD.1 ω]
  exact hD.2.1 ω zero_le

private lemma D_le_DPlus {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (t : ℝ≥0) (ω : Ω) :
    D t ω ≤ DPlus D t ω := by
  have : Nonempty (Ioi t) := ⟨⟨t + 1, lt_add_of_pos_right t zero_lt_one⟩⟩
  exact le_ciInf fun s => hD.2.1 ω (le_of_lt s.2)

private lemma DPlus_bddBelow {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (t : ℝ≥0) (ω : Ω) :
    BddBelow (Set.range fun s : Ioi t => D s ω) :=
  ⟨0, by rintro _ ⟨s, rfl⟩; exact D_nonneg hD s.1 ω⟩

private lemma stieltjes_D_eq {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (ω : Ω) :
    ∃ hf : Monotone (fun t : ℝ => D t.toNNReal ω),
      dividendMeasure D ω = hf.stieltjesFunction.measure ∧
      (∀ t < 0, hf.stieltjesFunction t = 0) ∧
      (∀ t : ℝ≥0, hf.stieltjesFunction (t : ℝ) = DPlus D t ω) := by
  have hf : Monotone (fun t : ℝ => D t.toNNReal ω) :=
    fun a b hab => hD.2.1 ω (Real.toNNReal_mono hab)
  refine ⟨hf, dif_pos hf, ?_, ?_⟩
  · intro t ht
    rw [Monotone.stieltjesFunction_eq]
    apply rightLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact ((congrArg (fun u => D u ω) (Real.toNNReal_of_nonpos (le_of_lt hs.2))).trans (hD.1 ω)).symm
  · intro t
    rw [Monotone.stieltjesFunction_eq]
    apply rightLim_eq_of_tendsto
    rw [tendsto_order]
    constructor
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hyt : t < y.toNNReal := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal y (le_trans t.coe_nonneg (le_of_lt (mem_Ioi.mp hy)))]
        exact mem_Ioi.mp hy
      exact lt_of_lt_of_le hb (ciInf_le (DPlus_bddBelow hD t ω) ⟨y.toNNReal, hyt⟩)
    · intro b hb
      have : Nonempty (Ioi t) := ⟨⟨t + 1, lt_add_of_pos_right t zero_lt_one⟩⟩
      obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt hb
      have hts : (t : ℝ) < (s.1 : ℝ) := s.2
      filter_upwards [Ioo_mem_nhdsGT hts] with y hy
      have hys : y.toNNReal ≤ s.1 := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal y (le_trans t.coe_nonneg (le_of_lt hy.1))]
        exact le_of_lt hy.2
      exact lt_of_le_of_lt (hD.2.1 ω hys) hs

private lemma dividendMeasure_singleton_zero {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (ω : Ω) :
    (dividendMeasure D ω) {0} = ENNReal.ofReal (DPlus D 0 ω) := by
  obtain ⟨hf, hmeas, hneg, hnn⟩ := stieltjes_D_eq hD ω
  rw [hmeas, StieltjesFunction.measure_singleton]
  have hleft : Function.leftLim hf.stieltjesFunction 0 = 0 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hneg t (mem_Iio.mp ht)).symm
  have h0 : hf.stieltjesFunction ((0 : ℝ≥0) : ℝ) = DPlus D 0 ω := hnn 0
  simp only [NNReal.coe_zero] at h0
  rw [h0, hleft, sub_zero]

private lemma dividendMeasure_Ioc {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (ω : Ω)
    (a b : ℝ≥0) :
    (dividendMeasure D ω) (Ioc (a : ℝ) (b : ℝ)) = ENNReal.ofReal (DPlus D b ω - DPlus D a ω) := by
  obtain ⟨hf, hmeas, _, hnn⟩ := stieltjes_D_eq hD ω
  rw [hmeas, StieltjesFunction.measure_Ioc, hnn b, hnn a]

private lemma dividendMeasure_Ioo_le {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (ω : Ω)
    (a b : ℝ≥0) (hb : 0 < b) :
    (dividendMeasure D ω) (Ioo (a : ℝ) (b : ℝ)) ≤ ENNReal.ofReal (D b ω - DPlus D a ω) := by
  obtain ⟨hf, hmeas, _, hnn⟩ := stieltjes_D_eq hD ω
  rw [hmeas, StieltjesFunction.measure_Ioo, hnn a]
  apply ENNReal.ofReal_le_ofReal
  have hbR : (0 : ℝ) < (b : ℝ) := hb
  have hleft : Function.leftLim hf.stieltjesFunction (b : ℝ) = D b ω := by
    apply leftLim_eq_of_tendsto
    rw [tendsto_order]
    constructor
    · intro c hc
      have hcont := hD.2.2.1 ω b
      rw [ContinuousWithinAt, tendsto_order] at hcont
      have hev := (hcont.1 c hc)
      rw [eventually_nhdsWithin_iff] at hev
      have hmap : Tendsto Real.toNNReal (𝓝 (b : ℝ)) (𝓝 b) := by
        simpa [Real.toNNReal_coe] using continuous_real_toNNReal.continuousAt.tendsto (x := (b : ℝ))
      filter_upwards [nhdsWithin_le_nhds (hmap.eventually hev), Ioo_mem_nhdsLT hbR] with y hy1 hy2
      have hyb : y.toNNReal ≤ b := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal y (le_of_lt hy2.1)]
        exact le_of_lt hy2.2
      have hnn_y : hf.stieltjesFunction (y.toNNReal : ℝ) = DPlus D y.toNNReal ω := hnn y.toNNReal
      rw [Real.coe_toNNReal y (le_of_lt hy2.1)] at hnn_y
      rw [hnn_y]
      exact lt_of_lt_of_le (hy1 hyb) (D_le_DPlus hD y.toNNReal ω)
    · intro c hc
      filter_upwards [Ioo_mem_nhdsLT hbR] with y hy
      have hnn_y : hf.stieltjesFunction (y.toNNReal : ℝ) = DPlus D y.toNNReal ω := hnn y.toNNReal
      rw [Real.coe_toNNReal y (le_of_lt hy.1)] at hnn_y
      rw [hnn_y]
      set m : ℝ≥0 := ⟨(y + (b : ℝ)) / 2, by linarith [hy.1, hbR]⟩
      have hym : y.toNNReal < m := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal y (le_of_lt hy.1)]
        change y < (y + (b : ℝ)) / 2; linarith [hy.2]
      have hmb : m ≤ b := by
        change (y + (b : ℝ)) / 2 ≤ (b : ℝ); linarith [hy.2]
      exact lt_of_le_of_lt (le_trans (ciInf_le (DPlus_bddBelow hD _ ω) ⟨m, hym⟩) (hD.2.1 ω hmb)) hc
  rw [hleft]

private lemma UPlus_nonneg_of_admissible {X : SpectrallyNegativeLevy P 𝓕} {x : ℝ} {D : ℝ≥0 → Ω → ℝ}
    (hD : IsAdmissible X x D) (ω : Ω) (t : ℝ≥0) (ht : t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) :
    0 ≤ UPlus X x D t ω := by
  have h := hD.2 ω t ht
  unfold UPlus DPlus riskProcess at *
  linarith

private lemma riskProcess_nonneg_of_lt_ruin {X : SpectrallyNegativeLevy P 𝓕} {x : ℝ} {D : ℝ≥0 → Ω → ℝ}
    {ω : Ω} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ruinTime X x D ω) :
    0 ≤ riskProcess X x D t ω := by
  by_contra hneg
  push Not at hneg
  exact not_le_of_gt ht (iInf₂_le t hneg)

private lemma ruinTime_eq_rat_iInf (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (ω : Ω) :
    ruinTime X x D ω =
      ⨅ (q : ℚ), if 0 ≤ q ∧ riskProcess X x D (q : ℝ).toNNReal ω < 0 then
        ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤ := by
  apply le_antisymm
  · refine le_iInf fun q => ?_
    split_ifs with hq
    · exact iInf₂_le (q : ℝ).toNNReal hq.2
    · exact le_top
  · refine le_iInf₂ fun t ht => ?_
    set η := -(riskProcess X x D t ω) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    have hrc := X.rightCont ω t
    rw [Metric.continuousWithinAt_iff] at hrc
    obtain ⟨δ, hδ_pos, hδ⟩ := hrc η hη
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hεR : (0 : ℝ) < (ε : ℝ) := hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (lt_min (lt_add_of_pos_right (t : ℝ) hδ_pos) (lt_add_of_pos_right (t : ℝ) hεR))
    have hq_nn : 0 ≤ q := by exact_mod_cast le_trans t.coe_nonneg (le_of_lt hq1)
    have hqR_nn : 0 ≤ (q : ℝ) := by exact_mod_cast hq_nn
    set sq := (q : ℝ).toNNReal
    have htsq : t ≤ sq := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hqR_nn]; exact le_of_lt hq1
    have hdist : dist sq t < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htsq)),
          Real.coe_toNNReal _ hqR_nn]
      linarith [lt_of_lt_of_le hq2 (min_le_left _ _)]
    have hX_near := hδ htsq hdist
    rw [Real.dist_eq] at hX_near
    have hD_mono : D t ω ≤ D sq ω := hD.2.1 ω htsq
    have hU_neg : riskProcess X x D sq ω < 0 := by
      have := (abs_lt.mp hX_near).2
      dsimp [η] at this
      unfold riskProcess at ht this ⊢
      linarith
    calc (⨅ q : ℚ, if 0 ≤ q ∧ riskProcess X x D (q : ℝ).toNNReal ω < 0 then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤)
        ≤ if 0 ≤ q ∧ riskProcess X x D sq ω < 0 then (sq : ℝ≥0∞) else ⊤ := iInf_le _ q
      _ = (sq : ℝ≥0∞) := if_pos ⟨hq_nn, hU_neg⟩
      _ ≤ ((t + ε : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hqR_nn]
          change (q : ℝ) ≤ (t : ℝ) + (ε : ℝ)
          exact le_of_lt (lt_of_lt_of_le hq2 (min_le_right _ _))
      _ = (t : ℝ≥0∞) + (ε : ℝ≥0∞) := ENNReal.coe_add t ε

private lemma measurable_ruinTime (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) :
    Measurable (ruinTime X x D) := by
  have heq : ruinTime X x D = fun ω =>
      ⨅ (q : ℚ), if 0 ≤ q ∧ riskProcess X x D (q : ℝ).toNNReal ω < 0 then
        ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤ := funext (ruinTime_eq_rat_iInf X x hD)
  rw [heq]
  apply Measurable.iInf
  intro q
  by_cases hq0 : 0 ≤ q
  · have hD_meas : Measurable (D (q : ℝ).toNNReal) := (hD.2.2.2 _).mono (𝓕.le _) le_rfl
    have hU_meas : Measurable (riskProcess X x D (q : ℝ).toNNReal) :=
      ((measurable_const.add (X_measurable X _)).sub hD_meas)
    have hsimp : (fun ω => if 0 ≤ q ∧ riskProcess X x D (q : ℝ).toNNReal ω < 0 then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) =
        fun ω => if riskProcess X x D (q : ℝ).toNNReal ω < 0 then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤ := by
      ext ω; simp [hq0]
    rw [hsimp]
    exact Measurable.ite (measurableSet_lt hU_meas measurable_const) measurable_const measurable_const
  · have hsimp : (fun ω => if 0 ≤ q ∧ riskProcess X x D (q : ℝ).toNNReal ω < 0 then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) = fun _ => ⊤ := by
      ext ω; simp [hq0]
    rw [hsimp]; exact measurable_const

private lemma measurableSet_le_ruinTime (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) ≤ ruinTime X x D ω} := by
  have heq : {ω | (t : ℝ≥0∞) ≤ ruinTime X x D ω} =
      ⋂ (q : ℚ), {ω | (0 ≤ q ∧ (q : ℝ).toNNReal < t) → 0 ≤ riskProcess X x D (q : ℝ).toNNReal ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_iInter, ruinTime_eq_rat_iInf X x hD ω, le_iInf_iff]
    constructor
    · intro h q ⟨hq0, hqt⟩
      by_contra hneg; push Not at hneg
      have h1 := h q
      rw [if_pos ⟨hq0, hneg⟩, ENNReal.coe_le_coe] at h1
      exact not_le_of_gt hqt h1
    · intro h q
      split_ifs with hq
      · rw [ENNReal.coe_le_coe]
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge (h q ⟨hq.1, hlt⟩) hq.2
      · exact le_top
  rw [heq]
  apply MeasurableSet.iInter
  intro q
  by_cases hq : 0 ≤ q ∧ (q : ℝ).toNNReal < t
  · have hsub : {ω | (0 ≤ q ∧ (q : ℝ).toNNReal < t) → 0 ≤ riskProcess X x D (q : ℝ).toNNReal ω} =
        {ω | 0 ≤ riskProcess X x D (q : ℝ).toNNReal ω} := by ext ω; simp [hq]
    rw [hsub]
    have hX_m : Measurable[𝓕 t] (X.X (q : ℝ).toNNReal) :=
      (X.adapted _).mono (𝓕.mono (le_of_lt hq.2)) le_rfl
    have hD_m : Measurable[𝓕 t] (D (q : ℝ).toNNReal) :=
      (hD.2.2.2 _).mono (𝓕.mono (le_of_lt hq.2)) le_rfl
    exact measurableSet_le measurable_const ((measurable_const.add hX_m).sub hD_m)
  · have hsub : {ω | (0 ≤ q ∧ (q : ℝ).toNNReal < t) → 0 ≤ riskProcess X x D (q : ℝ).toNNReal ω} = univ := by
      ext ω; simp [hq]
    rw [hsub]; exact MeasurableSet.univ

private lemma measurable_D_at_stop {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun ω => D (τ ω) ω) := by
  let approx : ℕ → Ω → ℝ≥0 := fun j ω =>
    (Nat.floor ((τ ω : ℝ) * (2 : ℝ) ^ j) : ℝ≥0) / ((2 : ℝ≥0) ^ j)
  have hmeas_j : ∀ j : ℕ, Measurable (fun ω => D (approx j ω) ω) := by
    intro j
    have hscaled_m : Measurable (fun ω => (τ ω : ℝ) * (2 : ℝ) ^ j) :=
      (continuous_id.mul continuous_const).measurable.comp (measurable_subtype_coe.comp hτ)
    intro s hs
    have hpre : (fun ω => D (approx j ω) ω) ⁻¹' s =
        ⋃ k : ℕ, ({ω | (k : ℝ) ≤ (τ ω : ℝ) * (2 : ℝ) ^ j ∧ (τ ω : ℝ) * (2 : ℝ) ^ j < (k : ℝ) + 1} ∩
          {ω | D ((k : ℝ≥0) / (2 : ℝ≥0) ^ j) ω ∈ s}) := by
      ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
      have hnn : 0 ≤ (τ ω : ℝ) * (2 : ℝ) ^ j := by positivity
      constructor
      · intro h
        refine ⟨Nat.floor ((τ ω : ℝ) * (2 : ℝ) ^ j), ⟨Nat.floor_le hnn, Nat.lt_floor_add_one _⟩, h⟩
      · rintro ⟨k, ⟨hk1, hk2⟩, h⟩
        have hk_eq : Nat.floor ((τ ω : ℝ) * (2 : ℝ) ^ j) = k :=
          (Nat.floor_eq_iff hnn).mpr ⟨hk1, hk2⟩
        dsimp only [approx]
        rwa [hk_eq]
    rw [hpre]
    refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
    · exact (measurableSet_le measurable_const hscaled_m).inter
        (measurableSet_lt hscaled_m measurable_const)
    · exact ((hD.2.2.2 _).mono (𝓕.le _) le_rfl) hs
  refine measurable_of_tendsto_metrizable hmeas_j (tendsto_pi_nhds.mpr fun ω => ?_)
  have hle : ∀ j : ℕ, approx j ω ≤ τ ω := by
    intro j
    rw [← NNReal.coe_le_coe]; dsimp [approx]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have htend_approx : Tendsto (fun j => approx j ω) atTop (𝓝 (τ ω)) := by
    rw [← NNReal.tendsto_coe]
    have hhi : Tendsto (fun j : ℕ => (τ ω : ℝ) - (1 / 2 : ℝ) ^ j) atTop (𝓝 (τ ω : ℝ)) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := (τ ω : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hhi tendsto_const_nhds ?_ ?_
    · intro j; dsimp only [approx]; push_cast
      have hlt := Nat.lt_floor_add_one ((τ ω : ℝ) * (2 : ℝ) ^ j)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hpow : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by
        rw [← mul_pow]; norm_num
      rw [le_div_iff₀ h2pos]
      linarith
    · intro j; exact NNReal.coe_le_coe.mpr (hle j)
  have hcont := hD.2.2.1 ω (τ ω)
  exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_approx
    (Eventually.of_forall hle))

private lemma E_surv_measurable_gt (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) {s r : ℝ≥0} (hsr : s < r) :
    MeasurableSet[𝓕 r] (E_surv X x D s) := by
  have heq : E_surv X x D s =
      ⋃ n : ℕ, {ω | ((min r (s + ⟨1 / (n + 1 : ℝ), by positivity⟩) : ℝ≥0) : ℝ≥0∞) ≤ ruinTime X x D ω} := by
    ext ω; simp only [E_surv, Set.mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hlt
      by_cases htop : ruinTime X x D ω = ⊤
      · exact ⟨0, by rw [htop]; exact le_top⟩
      · have hs_lt_toNN : (s : ℝ) < ((ruinTime X x D ω).toNNReal : ℝ) := by
          have : (s : ℝ≥0∞) < ((ruinTime X x D ω).toNNReal : ℝ≥0∞) := by
            rwa [ENNReal.coe_toNNReal htop]
          exact ENNReal.coe_lt_coe.mp this
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs_lt_toNN)
        refine ⟨n, ?_⟩
        rw [← ENNReal.coe_toNNReal htop, ENNReal.coe_le_coe]
        refine le_trans (min_le_right _ _) ?_
        change (s : ℝ) + 1 / (n + 1 : ℝ) ≤ ((ruinTime X x D ω).toNNReal : ℝ)
        linarith
    · rintro ⟨n, hn⟩
      have hlt_min : s < min r (s + ⟨1 / (n + 1 : ℝ), by positivity⟩) :=
        lt_min hsr (by
          change (s : ℝ) < (s : ℝ) + 1 / (n + 1 : ℝ)
          linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
      exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hlt_min) hn
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  exact 𝓕.mono (min_le_left _ _) _ (measurableSet_le_ruinTime X x hD _)

private lemma DPlus_measurable_gt {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D)
    {s r : ℝ≥0} (hsr : s < r) :
    Measurable[𝓕 r] (DPlus D s) := by
  let S_rat := {q : ℚ // (s : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (r : ℝ)}
  obtain ⟨q₀, hq₀1, hq₀2⟩ := exists_rat_btwn (show (s : ℝ) < (r : ℝ) from hsr)
  have : Nonempty S_rat := ⟨⟨q₀, hq₀1, le_of_lt hq₀2⟩⟩
  have heq : DPlus D s = fun ω =>
      (⨅ q : S_rat, ENNReal.ofReal (D (q.1 : ℝ).toNNReal ω)).toReal := by
    ext ω
    have h1 : DPlus D s ω = ⨅ q : S_rat, D (q.1 : ℝ).toNNReal ω := by
      apply le_antisymm
      · refine le_ciInf fun q => ?_
        have hsq : s < (q.1 : ℝ).toNNReal := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (le_trans s.coe_nonneg (le_of_lt q.2.1))]
          exact q.2.1
        exact ciInf_le (DPlus_bddBelow hD s ω) ⟨(q.1 : ℝ).toNNReal, hsq⟩
      · refine le_ciInf fun u => ?_
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (show (s : ℝ) < (u.1 : ℝ) from u.2) (show (s : ℝ) < (r : ℝ) from hsr))
        have hq_mem : (s : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (r : ℝ) := ⟨hq1, le_of_lt (lt_of_lt_of_le hq2 (min_le_right _ _))⟩
        have hqu : (q : ℝ).toNNReal ≤ u.1 := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans s.coe_nonneg (le_of_lt hq1))]
          exact le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))
        have hbdd : BddBelow (Set.range fun q' : S_rat => D (q'.1 : ℝ).toNNReal ω) :=
          ⟨0, by rintro _ ⟨q', rfl⟩; exact D_nonneg hD _ ω⟩
        exact le_trans (ciInf_le hbdd ⟨q, hq_mem⟩) (hD.2.1 ω hqu)
    have h2 : ENNReal.ofReal (⨅ q : S_rat, D (q.1 : ℝ).toNNReal ω) =
        ⨅ q : S_rat, ENNReal.ofReal (D (q.1 : ℝ).toNNReal ω) := by
      apply le_antisymm
      · refine le_iInf fun q => ENNReal.ofReal_le_ofReal ?_
        exact ciInf_le ⟨0, by rintro _ ⟨q', rfl⟩; exact D_nonneg hD _ ω⟩ q
      · set val := ⨅ q : S_rat, ENNReal.ofReal (D (q.1 : ℝ).toNNReal ω)
        have hlt_top : val < ⊤ := lt_of_le_of_lt (iInf_le _ ⟨q₀, hq₀1, le_of_lt hq₀2⟩) ENNReal.ofReal_lt_top
        rw [← ENNReal.ofReal_toReal (ne_of_lt hlt_top)]
        apply ENNReal.ofReal_le_ofReal
        refine le_ciInf fun q => ?_
        have hle : val ≤ ENNReal.ofReal (D (q.1 : ℝ).toNNReal ω) := iInf_le _ q
        exact (ENNReal.toReal_le_of_le_ofReal (D_nonneg hD _ ω) hle)
    have hnn_inf : 0 ≤ ⨅ q : S_rat, D (q.1 : ℝ).toNNReal ω :=
      le_ciInf fun q => D_nonneg hD _ ω
    rw [h1, ← h2, ENNReal.toReal_ofReal hnn_inf]
  rw [heq]
  refine ENNReal.measurable_toReal.comp (Measurable.iInf fun q => ENNReal.measurable_ofReal.comp ?_)
  have hqr : (q.1 : ℝ).toNNReal ≤ r := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans s.coe_nonneg (le_of_lt q.2.1))]
    exact q.2.2
  exact (hD.2.2.2 _).mono (𝓕.mono hqr) le_rfl

private lemma setLIntegral_Iic_grid_le {μ : Measure ℝ} {f : ℝ → ℝ≥0∞} {A : Set ℝ}
    (hA : A ⊆ Ici (0 : ℝ)) {h : ℝ} (_hh : 0 ≤ h) (n : ℕ) :
    ∫⁻ t in A ∩ Iic ((n : ℝ) * h), f t ∂μ ≤
      (∫⁻ t in A ∩ {(0 : ℝ)}, f t ∂μ) +
        ∑ j ∈ Finset.range n, ∫⁻ t in A ∩ Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h), f t ∂μ := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty, add_zero]
    have hsub : A ∩ Iic (0 : ℝ) ⊆ A ∩ {(0 : ℝ)} := by
      intro t ht; exact ⟨ht.1, mem_singleton_iff.mpr (le_antisymm ht.2 (hA ht.1))⟩
    exact lintegral_mono_set hsub
  | succ n ih =>
    have hsub : A ∩ Iic (((n + 1 : ℕ) : ℝ) * h) ⊆
        (A ∩ Iic ((n : ℝ) * h)) ∪ (A ∩ Ioc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) := by
      intro t ht
      by_cases hle : t ≤ (n : ℝ) * h
      · exact Or.inl ⟨ht.1, hle⟩
      · exact Or.inr ⟨ht.1, not_le.mp hle, ht.2⟩
    calc ∫⁻ t in A ∩ Iic (((n + 1 : ℕ) : ℝ) * h), f t ∂μ
        ≤ ∫⁻ t in (A ∩ Iic ((n : ℝ) * h)) ∪ (A ∩ Ioc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)), f t ∂μ :=
          lintegral_mono_set hsub
      _ ≤ (∫⁻ t in A ∩ Iic ((n : ℝ) * h), f t ∂μ) +
            (∫⁻ t in A ∩ Ioc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h), f t ∂μ) :=
          lintegral_union_le _ _ _
      _ ≤ ((∫⁻ t in A ∩ {(0 : ℝ)}, f t ∂μ) +
            ∑ j ∈ Finset.range n, ∫⁻ t in A ∩ Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h), f t ∂μ) +
            (∫⁻ t in A ∩ Ioc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h), f t ∂μ) :=
          add_le_add ih le_rfl
      _ = (∫⁻ t in A ∩ {(0 : ℝ)}, f t ∂μ) +
            ∑ j ∈ Finset.range (n + 1), ∫⁻ t in A ∩ Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h), f t ∂μ := by
          rw [Finset.sum_range_succ, add_assoc]

private lemma R_rem_tendsto_zero (X : SpectrallyNegativeLevy P 𝓕)
    {x K_cap T : ℝ} (hK : 0 ≤ K_cap) (hT : 0 < T)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) :
    let R_rem : ℕ → Ω → ℝ := fun k ω =>
      let n : ℕ := 2 ^ k
      let h := T / (n : ℝ)
      let t_pt : ℕ → ℝ≥0 := fun j => ⟨(j : ℝ) * h, by positivity⟩
      ∑ j ∈ Finset.range n,
        (E_surv X x D (t_pt j) \ E_surv X x D (t_pt (j + 1))).indicator
          (fun ω' => min K_cap (max 0 (D (ruinTime X x D ω').toNNReal ω' - D (t_pt j) ω'))) ω
    (∀ k, Integrable (R_rem k) P) ∧
      Tendsto (fun k => ∫ ω, R_rem k ω ∂P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := X.isProbability
  intro R_rem
  have hσ_meas : Measurable (fun ω => (ruinTime X x D ω).toNNReal) :=
    ENNReal.measurable_toNNReal.comp (measurable_ruinTime X x hD)
  have hDσ_meas : Measurable (fun ω => D (ruinTime X x D ω).toNNReal ω) :=
    measurable_D_at_stop hD hσ_meas
  have hR_meas : ∀ k, Measurable (R_rem k) := by
    intro k
    apply Finset.measurable_sum
    intro j _
    set h := T / ((2 ^ k : ℕ) : ℝ)
    have hh_pos : 0 < h := div_pos hT (by positivity)
    set tj : ℝ≥0 := ⟨(j : ℝ) * h, by positivity⟩
    set tj1 : ℝ≥0 := ⟨((j + 1 : ℕ) : ℝ) * h, by positivity⟩
    have hlt : tj < tj1 := by
      change (j : ℝ) * h < ((j + 1 : ℕ) : ℝ) * h
      rw [Nat.cast_add, Nat.cast_one, add_one_mul]; linarith
    have hlt2 : tj1 < tj1 + 1 := lt_add_of_pos_right _ zero_lt_one
    have hEj : MeasurableSet (E_surv X x D tj) := (𝓕.le _) _ (E_surv_measurable_gt X x hD hlt)
    have hEj1 : MeasurableSet (E_surv X x D tj1) := (𝓕.le _) _ (E_surv_measurable_gt X x hD hlt2)
    have hDj : Measurable (D tj) := (hD.2.2.2 tj).mono (𝓕.le tj) le_rfl
    exact (measurable_const.min (measurable_const.max (hDσ_meas.sub hDj))).indicator (hEj.diff hEj1)
  have hR_bdd : ∀ k ω, 0 ≤ R_rem k ω ∧ R_rem k ω ≤ K_cap := by
    intro k ω
    dsimp only [R_rem]
    set n : ℕ := 2 ^ k
    set h := T / (n : ℝ)
    have hh_pos : 0 < h := div_pos hT (by positivity)
    let t_pt : ℕ → ℝ≥0 := fun j => ⟨(j : ℝ) * h, by positivity⟩
    refine ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩
    · by_cases hm : ω ∈ E_surv X x D (t_pt j) \ E_surv X x D (t_pt (j + 1))
      · rw [Set.indicator_of_mem hm]; exact le_min hK (le_max_left _ _)
      · rw [Set.indicator_of_notMem hm]
    · by_cases hex : ∃ j₀ ∈ Finset.range n, ω ∈ E_surv X x D (t_pt j₀) \ E_surv X x D (t_pt (j₀ + 1))
      · obtain ⟨j₀, hj₀_mem, hj₀⟩ := hex
        rw [Finset.sum_eq_single j₀]
        · rw [Set.indicator_of_mem hj₀]; exact min_le_left _ _
        · intro j _ hne
          apply Set.indicator_of_notMem
          intro hj
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : t_pt (j + 1) ≤ t_pt j₀ := by
              change ((j + 1 : ℕ) : ℝ) * h ≤ (j₀ : ℝ) * h
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (le_of_lt hh_pos)
            exact hj.2 (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hle) hj₀.1)
          · have hle : t_pt (j₀ + 1) ≤ t_pt j := by
              change ((j₀ + 1 : ℕ) : ℝ) * h ≤ (j : ℝ) * h
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (le_of_lt hh_pos)
            exact hj₀.2 (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hle) hj.1)
        · intro hnot; exact absurd hj₀_mem hnot
      · push Not at hex
        have h0 : ∑ j ∈ Finset.range n,
            (E_surv X x D (t_pt j) \ E_surv X x D (t_pt (j + 1))).indicator
              (fun ω' => min K_cap (max 0 (D (ruinTime X x D ω').toNNReal ω' - D (t_pt j) ω'))) ω = 0 :=
          Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hex j hj) _
        rw [h0]; exact hK
  have hR_int : ∀ k, Integrable (R_rem k) P := fun k => by
    refine (integrable_const K_cap).mono' (hR_meas k).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hR_bdd k ω).1]
    exact (hR_bdd k ω).2
  refine ⟨hR_int, ?_⟩
  have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂P := by simp
  rw [h0]
  apply tendsto_integral_of_dominated_convergence (fun _ => K_cap)
  · exact fun k => (hR_meas k).aestronglyMeasurable
  · exact integrable_const K_cap
  · intro k; filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hR_bdd k ω).1]; exact (hR_bdd k ω).2
  · filter_upwards with ω
    set σ := ruinTime X x D ω
    by_cases hσ_in : (0 : ℝ≥0∞) < σ ∧ σ ≤ ENNReal.ofReal T
    · have hσ_ne_top : σ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hσ_in.2 ENNReal.ofReal_lt_top)
      set σ_nn := σ.toNNReal
      have hσ_coe : (σ_nn : ℝ≥0∞) = σ := ENNReal.coe_toNNReal hσ_ne_top
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hcont := hD.2.2.1 ω σ_nn
      rw [Metric.continuousWithinAt_iff] at hcont
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont ε hε
      have htend_mesh : Tendsto (fun k : ℕ => T * (1 / 2 : ℝ) ^ k) atTop (𝓝 (T * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
      rw [mul_zero] at htend_mesh
      have hev_mesh := (tendsto_order.mp htend_mesh).2 δ hδ_pos
      rw [eventually_atTop] at hev_mesh
      obtain ⟨K₁, hK₁⟩ := hev_mesh
      refine ⟨K₁, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hR_bdd k ω).1]
      dsimp only [R_rem]
      set n : ℕ := 2 ^ k
      set h := T / (n : ℝ)
      have hh_pos : 0 < h := div_pos hT (by positivity)
      have hh_lt_δ : h < δ := by
        have heq_h : h = T * (1 / 2 : ℝ) ^ k := by
          dsimp [h, n]; rw [one_div, inv_pow, div_eq_mul_inv]; push_cast; rfl
        rw [heq_h]; exact hK₁ k hk
      let t_pt : ℕ → ℝ≥0 := fun j => ⟨(j : ℝ) * h, by positivity⟩
      by_cases hex : ∃ j₀ ∈ Finset.range n, ω ∈ E_surv X x D (t_pt j₀) \ E_surv X x D (t_pt (j₀ + 1))
      · obtain ⟨j₀, hj₀_mem, hj₀⟩ := hex
        rw [Finset.sum_eq_single j₀]
        · rw [Set.indicator_of_mem hj₀]
          have hj₀_lt : t_pt j₀ < σ_nn := ENNReal.coe_lt_coe.mp (hσ_coe.symm ▸ hj₀.1)
          have hj₀1_ge : σ_nn ≤ t_pt (j₀ + 1) := ENNReal.coe_le_coe.mp (hσ_coe.symm ▸ not_lt.mp hj₀.2)
          have hdist : dist (t_pt j₀) σ_nn < δ := by
            rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (le_of_lt hj₀_lt))), neg_sub]
            have hstep_h : (t_pt (j₀ + 1) : ℝ) - (t_pt j₀ : ℝ) = h := by
              change ((j₀ + 1 : ℕ) : ℝ) * h - (j₀ : ℝ) * h = h; push_cast; ring
            have hle_R : (σ_nn : ℝ) ≤ (t_pt (j₀ + 1) : ℝ) := hj₀1_ge
            linarith
          have hD_close := hδ (le_of_lt hj₀_lt) hdist
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hD.2.1 ω (le_of_lt hj₀_lt)))] at hD_close
          exact lt_of_le_of_lt (min_le_right _ _) (max_lt hε hD_close)
        · intro j _ hne
          apply Set.indicator_of_notMem
          intro hj
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : t_pt (j + 1) ≤ t_pt j₀ := by
              change ((j + 1 : ℕ) : ℝ) * h ≤ (j₀ : ℝ) * h
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (le_of_lt hh_pos)
            exact hj.2 (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hle) hj₀.1)
          · have hle : t_pt (j₀ + 1) ≤ t_pt j := by
              change ((j₀ + 1 : ℕ) : ℝ) * h ≤ (j : ℝ) * h
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (le_of_lt hh_pos)
            exact hj₀.2 (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hle) hj.1)
        · intro hnot; exact absurd hj₀_mem hnot
      · push Not at hex
        rw [Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hex j hj) _]
        exact hε
    · refine tendsto_const_nhds.congr fun k => ?_
      dsimp only [R_rem]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      apply Set.indicator_of_notMem
      intro hmem
      apply hσ_in
      refine ⟨lt_of_le_of_lt zero_le hmem.1, ?_⟩
      refine le_trans (not_lt.mp hmem.2) ?_
      have hval := @ENNReal.ofReal_coe_nnreal ⟨((j + 1 : ℕ) : ℝ) * (T / ((2 ^ k : ℕ) : ℝ)), by positivity⟩
      rw [← hval]
      apply ENNReal.ofReal_le_ofReal
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      calc ((j + 1 : ℕ) : ℝ) * (T / ((2 ^ k : ℕ) : ℝ))
          ≤ ((2 ^ k : ℕ) : ℝ) * (T / ((2 ^ k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hj_le (div_nonneg (le_of_lt hT) (by positivity))
        _ = T := mul_div_cancel₀ T (by positivity)

private lemma min_add_le_of_nonneg {K a b : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min K (a + b) ≤ min K a + min K b := by
  rcases le_total K a with h1 | h1
  · rw [min_eq_left h1]; exact le_trans (min_le_left _ _) (le_add_of_nonneg_right (le_min hK hb))
  · rw [min_eq_right h1]
    rcases le_total K b with h2 | h2
    · rw [min_eq_left h2]; exact le_trans (min_le_left _ _) (le_add_of_nonneg_left ha)
    · rw [min_eq_right h2]; exact min_le_right _ _

private lemma min_sum_le {K : ℝ} (hK : 0 ≤ K) (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    min K (∑ j ∈ s, f j) ≤ ∑ j ∈ s, min K (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [hK]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (min_add_le_of_nonneg hK (hf a) (Finset.sum_nonneg fun j _ => hf j))
      (add_le_add_right ih _)

private lemma UPlus_le_of_cap {X : SpectrallyNegativeLevy P 𝓕} {x C : ℝ} (hC : 0 ≤ C)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsAdmissibleLe X x (ENNReal.ofReal C) D) (t : ℝ≥0) (ω : Ω) :
    UPlus X x D t ω ≤ C := by
  apply le_of_forall_pos_lt_add
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨δ, hδ, hδX⟩ := Metric.continuousWithinAt_iff.mp (X.rightCont ω t) (η / 2) hη2
  have : Nonempty (Ioi t) := ⟨⟨t + 1, show t < t + 1 from lt_add_of_pos_right _ zero_lt_one⟩⟩
  have hlt : (⨅ s : Ioi t, D s ω) < DPlus D t ω + η / 2 := lt_add_of_pos_right _ hη2
  obtain ⟨⟨s, hs⟩, hsD⟩ := exists_lt_of_ciInf_lt hlt
  set δ' : ℝ≥0 := ⟨δ / 2, by positivity⟩
  set s' : ℝ≥0 := min s (t + δ')
  have hδ'pos : 0 < δ' := by change (0 : ℝ) < δ / 2; positivity
  have hts' : t < s' := lt_min hs (lt_add_of_pos_right _ hδ'pos)
  have hdist : dist s' t < δ := by
    rw [NNReal.dist_eq]
    have h1 : (s' : ℝ) ≤ (t : ℝ) + δ / 2 := by
      have := min_le_right s (t + δ')
      exact_mod_cast this
    have h2 : (t : ℝ) < (s' : ℝ) := hts'
    rw [abs_of_pos (sub_pos.mpr h2)]
    linarith
  have hX := hδX (show s' ∈ Ici t from le_of_lt hts') hdist
  rw [Real.dist_eq] at hX
  have hX' := (abs_lt.mp hX).1
  have hcap := hD.2 ω s' (lt_of_le_of_lt bot_le hts')
  rw [ENNReal.ofReal_le_ofReal_iff hC] at hcap
  have hDs : D s' ω ≤ D s ω := hD.1.1.2.1 ω (min_le_left _ _)
  unfold UPlus
  unfold riskProcess at hcap
  linarith

private lemma grid_pathwise (X : SpectrallyNegativeLevy P 𝓕)
    {q x C T s K : ℝ} (hq : 0 < q) (hT : 0 < T) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hK : 0 ≤ K)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsAdmissible X x D)
    {F : ℝ → ℝ} (hF_nn : ∀ y, 0 ≤ F y)
    (hF_grad : ∀ u v, 0 ≤ u → u ≤ v → s * (v - u) ≤ F v - F u)
    {n : ℕ} (hn : 0 < n) {ω : Ω}
    (hUZ : ∀ t : ℝ≥0, UPlus X x D t ω ≤ C) :
    let h := T / (n : ℝ)
    let t_pt : ℕ → ℝ≥0 := fun j => ⟨(j : ℝ) * h, by positivity⟩
    let z_clip : ℕ → Ω → ℝ := fun j ω' => min (max 0 (UPlus X x D (t_pt j) ω')) C
    let R_cell : ℕ → Ω → ℝ := fun j ω' =>
      (E_surv X x D (t_pt j) \ E_surv X x D (t_pt (j + 1))).indicator
        (fun ω'' => min K (max 0 (D (ruinTime X x D ω'').toNNReal ω'' - D (t_pt j) ω''))) ω'
    let Ψ := F x + (∑ j ∈ Finset.range n,
      (Real.exp (-(q * (t_pt (j + 1) : ℝ))) *
          (E_surv X x D (t_pt j)).indicator (fun ω' => F (z_clip j ω' + (X.X (t_pt (j + 1)) ω' - X.X (t_pt j) ω'))) ω -
        Real.exp (-(q * (t_pt j : ℝ))) *
          (E_surv X x D (t_pt j)).indicator (fun ω' => F (z_clip j ω')) ω)) +
      ∑ j ∈ Finset.range n, R_cell j ω
    0 ≤ Ψ ∧
      ENNReal.ofReal s * min (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
          ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)) (ENNReal.ofReal K) ≤
        ENNReal.ofReal (Real.exp (q * h)) * ENNReal.ofReal Ψ := by
  intro h t_pt z_clip R_cell Ψ
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hh_pos : 0 < h := div_pos hT hnR
  have hnh : (n : ℝ) * h = T := mul_div_cancel₀ T (ne_of_gt hnR)
  set σ := ruinTime X x D ω
  set μ := dividendMeasure D ω
  have ht_val : ∀ k : ℕ, (t_pt k : ℝ) = (k : ℝ) * h := fun _ => rfl
  have ht_succ : ∀ k : ℕ, (t_pt (k + 1) : ℝ) = (t_pt k : ℝ) + h := fun k => by
    rw [ht_val, ht_val, Nat.cast_add, Nat.cast_one, add_one_mul]
  have ht_lt_succ : ∀ k : ℕ, t_pt k < t_pt (k + 1) := fun k => by
    rw [← NNReal.coe_lt_coe, ht_succ]; linarith
  have hA_sub : paymentTimes σ ⊆ Ici (0 : ℝ) := fun t ht => ht.1
  have hgrid := setLIntegral_Iic_grid_le (μ := μ)
    (f := fun t => ENNReal.ofReal (Real.exp (-(q * t)))) hA_sub (le_of_lt hh_pos) n
  rw [hnh] at hgrid
  have h0_inter : paymentTimes σ ∩ {(0 : ℝ)} = {(0 : ℝ)} :=
    inter_eq_right.mpr (fun t ht => by rw [mem_singleton_iff.mp ht]; exact ⟨le_rfl, Or.inl rfl⟩)
  rw [h0_inter] at hgrid
  have h0_val : ∫⁻ t in {(0 : ℝ)}, ENNReal.ofReal (Real.exp (-(q * t))) ∂μ ≤
      ENNReal.ofReal (Real.exp (q * h)) * ENNReal.ofReal (DPlus D 0 ω) := by
    have hcongr : ∫⁻ t in {(0 : ℝ)}, ENNReal.ofReal (Real.exp (-(q * t))) ∂μ =
        ∫⁻ _ in {(0 : ℝ)}, (1 : ℝ≥0∞) ∂μ := by
      apply setLIntegral_congr_fun (measurableSet_singleton 0)
      intro t ht; rw [mem_singleton_iff.mp ht]; simp
    rw [hcongr, setLIntegral_const, one_mul, dividendMeasure_singleton_zero hD.1 ω]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (q * h)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (le_of_lt (mul_pos hq hh_pos)))
    calc ENNReal.ofReal (DPlus D 0 ω) = 1 * ENNReal.ofReal (DPlus D 0 ω) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp (q * h)) * ENNReal.ofReal (DPlus D 0 ω) :=
          mul_le_mul_of_nonneg_right h1 zero_le
  let V : ℕ → ℝ := fun j =>
    Real.exp (-(q * (t_pt j : ℝ))) * (E_surv X x D (t_pt j)).indicator (fun ω' => F (z_clip j ω')) ω
  let δ_cash : ℕ → ℝ := fun j =>
    (μ (paymentTimes σ ∩ Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h))).toReal
  have hcell_lt_top : ∀ j < n, μ (paymentTimes σ ∩ Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)) < ⊤ := by
    intro j _
    refine lt_of_le_of_lt (measure_mono inter_subset_right) ?_
    change μ (Ioc (t_pt j : ℝ) (t_pt (j + 1) : ℝ)) < ⊤
    rw [dividendMeasure_Ioc hD.1 ω]
    exact ENNReal.ofReal_lt_top
  have hcell_disc : ∀ j ∈ Finset.range n,
      ∫⁻ t in paymentTimes σ ∩ Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂μ ≤
      ENNReal.ofReal (Real.exp (q * h)) *
        ENNReal.ofReal (Real.exp (-(q * (t_pt (j + 1) : ℝ))) * δ_cash j) := by
    intro j hj
    set S_j := paymentTimes σ ∩ Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)
    calc ∫⁻ t in S_j, ENNReal.ofReal (Real.exp (-(q * t))) ∂μ
        ≤ ∫⁻ _ in S_j, ENNReal.ofReal (Real.exp (q * h) * Real.exp (-(q * (t_pt (j + 1) : ℝ)))) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem ((measurableSet_Ici.inter ((measurableSet_singleton 0).union
            (measurableSet_lt ENNReal.measurable_ofReal measurable_const))).inter measurableSet_Ioc)] with t ht
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have ht_gt : (j : ℝ) * h < t := ht.2.1
          rw [ht_succ, ht_val]
          have hq_lt : q * ((j : ℝ) * h) < q * t := mul_lt_mul_of_pos_left ht_gt hq
          have hring : q * h + -(q * ((j : ℝ) * h + h)) = -(q * ((j : ℝ) * h)) := by ring
          rw [hring]; linarith
      _ = ENNReal.ofReal (Real.exp (q * h) * Real.exp (-(q * (t_pt (j + 1) : ℝ)))) * μ S_j := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (Real.exp (q * h)) *
            ENNReal.ofReal (Real.exp (-(q * (t_pt (j + 1) : ℝ))) * δ_cash j) := by
          rw [ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), mul_assoc,
              ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
              ENNReal.ofReal_toReal (ne_of_lt (hcell_lt_top j (Finset.mem_range.mp hj)))]
  let A : ℕ → Set Ω := fun j => E_surv X x D (t_pt j) \ E_surv X x D (t_pt (j + 1))
  let a : ℕ → ℝ := fun j => Real.exp (-(q * (t_pt (j + 1) : ℝ))) * δ_cash j
  let Q : ℕ → ℝ := fun j => (A j).indicator (fun _ => a j) ω
  let Rf : ℕ → ℝ := fun j => (A j).indicator
      (fun ω'' => max 0 (D (ruinTime X x D ω'').toNNReal ω'' - D (t_pt j) ω'')) ω
  let stp : ℕ → ℝ := fun j => Real.exp (-(q * (t_pt (j + 1) : ℝ))) *
      (E_surv X x D (t_pt j)).indicator
        (fun ω' => F (z_clip j ω' + (X.X (t_pt (j + 1)) ω' - X.X (t_pt j) ω'))) ω - V j
  have ha_nn : ∀ j, 0 ≤ a j := fun j => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hcell : ∀ j ∈ Finset.range n,
      s * (a j - Q j) + V (j + 1) - V j ≤ stp j ∧ 0 ≤ Q j ∧ Q j ≤ a j ∧ Q j ≤ Rf j := by
    intro j hj
    by_cases hEj : ω ∈ E_surv X x D (t_pt j)
    · have hU_nn_j : 0 ≤ UPlus X x D (t_pt j) ω :=
        UPlus_nonneg_of_admissible hD ω (t_pt j) (Or.inr hEj)
      have hz_eq_j : z_clip j ω = UPlus X x D (t_pt j) ω := by
        dsimp [z_clip]
        rw [max_eq_right hU_nn_j, min_eq_left (hUZ (t_pt j))]
      by_cases hEj1 : ω ∈ E_surv X x D (t_pt (j + 1))
      · have hnot_diff : ω ∉ A j := fun hc => hc.2 hEj1
        have hQ0 : Q j = 0 := Set.indicator_of_notMem hnot_diff _
        have hRf0 : Rf j = 0 := Set.indicator_of_notMem hnot_diff _
        have hU_nn_j1 : 0 ≤ UPlus X x D (t_pt (j + 1)) ω :=
          UPlus_nonneg_of_admissible hD ω (t_pt (j + 1)) (Or.inr hEj1)
        have hz_eq_j1 : z_clip (j + 1) ω = UPlus X x D (t_pt (j + 1)) ω := by
          dsimp [z_clip]
          rw [max_eq_right hU_nn_j1, min_eq_left (hUZ (t_pt (j + 1)))]
        have hS_eq : paymentTimes σ ∩ Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) =
            Ioc (t_pt j : ℝ) (t_pt (j + 1) : ℝ) := by
          apply inter_eq_right.mpr
          intro t ht
          refine ⟨le_trans (t_pt j).coe_nonneg (le_of_lt ht.1), Or.inr ?_⟩
          have ht_le : ENNReal.ofReal t ≤ (t_pt (j + 1) : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal ht.2
          exact lt_of_le_of_lt ht_le hEj1
        have hδ_eq : δ_cash j = DPlus D (t_pt (j + 1)) ω - DPlus D (t_pt j) ω := by
          dsimp [δ_cash]; rw [hS_eq, dividendMeasure_Ioc hD.1 ω]
          exact ENNReal.toReal_ofReal (sub_nonneg.mpr (by
            apply le_ciInf; intro s
            exact ciInf_le (DPlus_bddBelow hD.1 (t_pt j) ω) ⟨s.1, lt_trans (ht_lt_succ j) s.2⟩))
        have hδ_nn : 0 ≤ δ_cash j := by
          dsimp [δ_cash]; exact ENNReal.toReal_nonneg
        have hrel : z_clip j ω + (X.X (t_pt (j + 1)) ω - X.X (t_pt j) ω) =
            z_clip (j + 1) ω + δ_cash j := by
          rw [hz_eq_j, hz_eq_j1, hδ_eq]; unfold UPlus; ring
        have hgrad := hF_grad (z_clip (j + 1) ω) (z_clip (j + 1) ω + δ_cash j)
          (by rw [hz_eq_j1]; exact hU_nn_j1) (by linarith)
        have hsub : z_clip (j + 1) ω + δ_cash j - z_clip (j + 1) ω = δ_cash j := by ring
        rw [hsub] at hgrad
        refine ⟨?_, by rw [hQ0], by rw [hQ0]; exact ha_nn j, by rw [hQ0, hRf0]⟩
        have hV1 : V (j + 1) = Real.exp (-(q * (t_pt (j + 1) : ℝ))) * F (z_clip (j + 1) ω) := by
          simp only [V, Set.indicator_of_mem hEj1]
        have hstp : stp j = Real.exp (-(q * (t_pt (j + 1) : ℝ))) *
            F (z_clip (j + 1) ω + δ_cash j) - V j := by
          simp only [stp, Set.indicator_of_mem hEj, hrel]
        rw [hV1, hstp, hQ0]
        have hmul := mul_le_mul_of_nonneg_left hgrad (Real.exp_pos (-(q * (t_pt (j + 1) : ℝ)))).le
        have ha_eq : a j = Real.exp (-(q * (t_pt (j + 1) : ℝ))) * δ_cash j := rfl
        rw [ha_eq]
        nlinarith
      ·
        have hmem_diff : ω ∈ A j := ⟨hEj, hEj1⟩
        have hQa : Q j = a j := Set.indicator_of_mem hmem_diff _
        have hσ_le : σ ≤ (t_pt (j + 1) : ℝ≥0∞) := not_lt.mp hEj1
        have hσ_ne_top : σ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hσ_le ENNReal.coe_lt_top)
        set σ_nn := σ.toNNReal
        have hσ_coe : (σ_nn : ℝ≥0∞) = σ := ENNReal.coe_toNNReal hσ_ne_top
        have hσ_gt_j : t_pt j < σ_nn := ENNReal.coe_lt_coe.mp (hσ_coe.symm ▸ hEj)
        have hσ_pos : 0 < σ_nn := lt_of_le_of_lt bot_le hσ_gt_j
        have hRf : Rf j = max 0 (D σ_nn ω - D (t_pt j) ω) := Set.indicator_of_mem hmem_diff _
        have hS_sub : paymentTimes σ ∩ Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) ⊆
            Ioo (t_pt j : ℝ) (σ_nn : ℝ) := by
          intro t ht
          have ht_gt0 : 0 < t := lt_of_le_of_lt (by positivity) ht.2.1
          have ht_lt_σ : ENNReal.ofReal t < σ := ht.1.2.resolve_left (ne_of_gt ht_gt0)
          rw [← hσ_coe, ← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hσ_pos)] at ht_lt_σ
          exact ⟨ht.2.1, ht_lt_σ⟩
        have hδ_le1 : δ_cash j ≤ D σ_nn ω - DPlus D (t_pt j) ω := by
          dsimp [δ_cash]
          have h1 := le_trans (measure_mono hS_sub) (dividendMeasure_Ioo_le hD.1 ω (t_pt j) σ_nn hσ_pos)
          exact ENNReal.toReal_le_of_le_ofReal (by
            have : DPlus D (t_pt j) ω ≤ D σ_nn ω := by
              set m_mid : ℝ≥0 := ⟨((t_pt j : ℝ) + (σ_nn : ℝ)) / 2, by positivity⟩
              have hm1 : t_pt j < m_mid := by
                change (t_pt j : ℝ) < ((t_pt j : ℝ) + (σ_nn : ℝ)) / 2
                linarith [show (t_pt j : ℝ) < (σ_nn : ℝ) from hσ_gt_j]
              have hm2 : m_mid ≤ σ_nn := by
                change ((t_pt j : ℝ) + (σ_nn : ℝ)) / 2 ≤ (σ_nn : ℝ)
                linarith [show (t_pt j : ℝ) < (σ_nn : ℝ) from hσ_gt_j]
              exact le_trans (ciInf_le (DPlus_bddBelow hD.1 _ ω) ⟨m_mid, hm1⟩) (hD.1.2.1 ω hm2)
            linarith) h1
        have hδ_nn : 0 ≤ δ_cash j := ENNReal.toReal_nonneg
        have hexp_le1 : Real.exp (-(q * (t_pt (j + 1) : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (le_of_lt hq) (t_pt (j + 1)).coe_nonneg])
        have ha_le : a j ≤ δ_cash j := by
          calc a j = Real.exp (-(q * (t_pt (j + 1) : ℝ))) * δ_cash j := rfl
            _ ≤ 1 * δ_cash j := mul_le_mul_of_nonneg_right hexp_le1 hδ_nn
            _ = δ_cash j := one_mul _
        have hDD := D_le_DPlus hD.1 (t_pt j) ω
        refine ⟨?_, by rw [hQa]; exact ha_nn j, by rw [hQa], ?_⟩
        · have hV1 : V (j + 1) = 0 := by
            simp only [V, Set.indicator_of_notMem hEj1, mul_zero]
          have hstp : stp j = Real.exp (-(q * (t_pt (j + 1) : ℝ))) *
              F (z_clip j ω + (X.X (t_pt (j + 1)) ω - X.X (t_pt j) ω)) - V j := by
            simp only [stp, Set.indicator_of_mem hEj]
          rw [hV1, hstp, hQa, sub_self, mul_zero, zero_add]
          have := mul_nonneg (Real.exp_pos (-(q * (t_pt (j + 1) : ℝ)))).le
            (hF_nn (z_clip j ω + (X.X (t_pt (j + 1)) ω - X.X (t_pt j) ω)))
          linarith
        · rw [hQa, hRf]
          exact le_trans ha_le (le_trans hδ_le1 (le_trans (by linarith) (le_max_right _ _)))
    ·
      have hEj1 : ω ∉ E_surv X x D (t_pt (j + 1)) :=
        fun hc => hEj (lt_trans (ENNReal.coe_lt_coe.mpr (ht_lt_succ j)) hc)
      have hnA : ω ∉ A j := fun hc => hEj hc.1
      have hS_empty : paymentTimes σ ∩ Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) = ∅ := by
        ext t; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨ht1, ht2⟩
        have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht2.1
        have ht_lt : ENNReal.ofReal t < σ := ht1.2.resolve_left (ne_of_gt ht_pos)
        have hle_t : (t_pt j : ℝ≥0∞) < ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff ht_pos]
          exact ht2.1
        exact hEj (lt_trans hle_t ht_lt)
      have hδ0 : δ_cash j = 0 := by dsimp [δ_cash]; rw [hS_empty]; simp
      have ha0 : a j = 0 := by simp only [a, hδ0, mul_zero]
      have hQ0 : Q j = 0 := Set.indicator_of_notMem hnA _
      have hRf0 : Rf j = 0 := Set.indicator_of_notMem hnA _
      have hV0 : V j = 0 := by simp only [V, Set.indicator_of_notMem hEj, mul_zero]
      have hV1 : V (j + 1) = 0 := by simp only [V, Set.indicator_of_notMem hEj1, mul_zero]
      have hstp : stp j = 0 := by simp only [stp, Set.indicator_of_notMem hEj, mul_zero, hV0, sub_zero]
      refine ⟨?_, by rw [hQ0], by rw [hQ0, ha0], by rw [hQ0, hRf0]⟩
      rw [ha0, hQ0, hV0, hV1, hstp]; simp
  have hd0_nn : 0 ≤ DPlus D 0 ω := by rw [← hD.1.1 ω]; exact D_le_DPlus hD.1 0 ω
  have h0_bound : s * DPlus D 0 ω + V 0 ≤ F x := by
    have hadm0 : 0 ≤ UPlus X x D 0 ω := UPlus_nonneg_of_admissible hD ω 0 (Or.inl rfl)
    have hU0_eq : UPlus X x D 0 ω = x - DPlus D 0 ω := by
      unfold UPlus; rw [X.X_zero ω]; ring
    have hgrad0 := hF_grad (x - DPlus D 0 ω) x (by linarith) (by linarith)
    have hsub : x - (x - DPlus D 0 ω) = DPlus D 0 ω := by ring
    rw [hsub] at hgrad0
    have ht0 : t_pt 0 = 0 := by ext; change ((0 : ℕ) : ℝ) * h = 0; simp
    dsimp only [V]
    rw [ht0]
    simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]
    by_cases hE0 : ω ∈ E_surv X x D 0
    · rw [Set.indicator_of_mem hE0]
      have hz0 : z_clip 0 ω = x - DPlus D 0 ω := by
        dsimp [z_clip]; rw [ht0, max_eq_right hadm0, hU0_eq, min_eq_left (by rw [← hU0_eq]; exact hUZ 0)]
      rw [hz0]; linarith
    · rw [Set.indicator_of_notMem hE0, add_zero]
      linarith [hF_nn (x - DPlus D 0 ω)]
  have htel : s * (DPlus D 0 ω + ∑ j ∈ Finset.range n, (a j - Q j)) + V n ≤
      F x + ∑ j ∈ Finset.range n, stp j := by
    have h1 := Finset.sum_le_sum (fun j hj => (hcell j hj).1)
    have heq : ∑ j ∈ Finset.range n, (s * (a j - Q j) + V (j + 1) - V j) =
        s * ∑ j ∈ Finset.range n, (a j - Q j) + (V n - V 0) := by
      rw [Finset.mul_sum, ← Finset.sum_range_sub (fun j => V j) n, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [heq] at h1
    nlinarith [h0_bound]
  have hVn_nn : 0 ≤ V n := by
    dsimp [V]; apply mul_nonneg (le_of_lt (Real.exp_pos _))
    by_cases hnE : ω ∈ E_surv X x D (t_pt n)
    · rw [Set.indicator_of_mem hnE]; exact hF_nn _
    · rw [Set.indicator_of_notMem hnE]
  have hQ_nn : ∀ j ∈ Finset.range n, 0 ≤ Q j := fun j hj => (hcell j hj).2.1
  have haQ_nn : 0 ≤ ∑ j ∈ Finset.range n, (a j - Q j) :=
    Finset.sum_nonneg fun j hj => sub_nonneg.mpr (hcell j hj).2.2.1
  set B := F x + ∑ j ∈ Finset.range n, stp j with hB_def
  have hB_nn : 0 ≤ B := by
    have := mul_nonneg hs0 (add_nonneg hd0_nn haQ_nn)
    linarith
  have hRf_nn : ∀ j, 0 ≤ Rf j := by
    intro j; by_cases hm : ω ∈ A j
    · simp only [Rf, Set.indicator_of_mem hm]; exact le_max_left _ _
    · simp only [Rf, Set.indicator_of_notMem hm, le_refl]
  have hRc : ∀ j, R_cell j ω = min K (Rf j) := by
    intro j; by_cases hm : ω ∈ A j
    · simp only [R_cell, Rf]; rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    · simp only [R_cell, Rf]; rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, min_eq_right hK]
  have hsumR : min K (∑ j ∈ Finset.range n, Rf j) ≤ ∑ j ∈ Finset.range n, R_cell j ω := by
    rw [Finset.sum_congr rfl (fun j _ => hRc j)]; exact min_sum_le hK _ Rf hRf_nn
  have hRc_nn : 0 ≤ ∑ j ∈ Finset.range n, R_cell j ω :=
    Finset.sum_nonneg fun j _ => by rw [hRc j]; exact le_min hK (hRf_nn j)
  have hQR : ∑ j ∈ Finset.range n, Q j ≤ ∑ j ∈ Finset.range n, Rf j :=
    Finset.sum_le_sum fun j hj => (hcell j hj).2.2.2
  have hQs_nn : 0 ≤ ∑ j ∈ Finset.range n, Q j := Finset.sum_nonneg hQ_nn
  have hΨ_eq : Ψ = B + ∑ j ∈ Finset.range n, R_cell j ω := rfl
  set S := DPlus D 0 ω + ∑ j ∈ Finset.range n, a j with hS_def
  have hS_nn : 0 ≤ S := add_nonneg hd0_nn (Finset.sum_nonneg fun j _ => ha_nn j)
  have hsS : s * S ≤ B + ∑ j ∈ Finset.range n, Q j := by
    have hsplit : S = (DPlus D 0 ω + ∑ j ∈ Finset.range n, (a j - Q j)) + ∑ j ∈ Finset.range n, Q j := by
      rw [hS_def, Finset.sum_sub_distrib]; ring
    rw [hsplit, mul_add]
    have : s * ∑ j ∈ Finset.range n, Q j ≤ ∑ j ∈ Finset.range n, Q j :=
      mul_le_of_le_one_left hQs_nn hs1
    linarith
  have hmain_real : s * min S K ≤ Ψ := by
    rw [hΨ_eq]
    rcases le_total (∑ j ∈ Finset.range n, Q j) K with hQK | hKQ
    · have h1 : s * min S K ≤ s * S := mul_le_mul_of_nonneg_left (min_le_left _ _) hs0
      have h2 : ∑ j ∈ Finset.range n, Q j ≤ min K (∑ j ∈ Finset.range n, Rf j) := le_min hQK hQR
      linarith
    · have h1 : s * min S K ≤ K := by
        calc s * min S K ≤ 1 * min S K := mul_le_mul_of_nonneg_right hs1 (le_min hS_nn hK)
          _ ≤ K := by rw [one_mul]; exact min_le_right _ _
      have h2 : K ≤ min K (∑ j ∈ Finset.range n, Rf j) := le_min le_rfl (le_trans hKQ hQR)
      linarith
  have hsum_nn : ∀ j ∈ Finset.range n, 0 ≤ Real.exp (-(q * (t_pt (j + 1) : ℝ))) * δ_cash j :=
    fun j _ => ha_nn j
  have hDiv : ∫⁻ t in paymentTimes σ ∩ Iic T, ENNReal.ofReal (Real.exp (-(q * t))) ∂μ ≤
      ENNReal.ofReal (Real.exp (q * h)) * ENNReal.ofReal S := by
    calc ∫⁻ t in paymentTimes σ ∩ Iic T, ENNReal.ofReal (Real.exp (-(q * t))) ∂μ
        ≤ (∫⁻ t in {(0 : ℝ)}, ENNReal.ofReal (Real.exp (-(q * t))) ∂μ) +
            ∑ j ∈ Finset.range n, ∫⁻ t in paymentTimes σ ∩ Ioc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h),
              ENNReal.ofReal (Real.exp (-(q * t))) ∂μ := hgrid
      _ ≤ ENNReal.ofReal (Real.exp (q * h)) * ENNReal.ofReal (DPlus D 0 ω) +
            ∑ j ∈ Finset.range n, ENNReal.ofReal (Real.exp (q * h)) *
              ENNReal.ofReal (Real.exp (-(q * (t_pt (j + 1) : ℝ))) * δ_cash j) :=
            add_le_add h0_val (Finset.sum_le_sum hcell_disc)
      _ = ENNReal.ofReal (Real.exp (q * h)) *
            (ENNReal.ofReal (DPlus D 0 ω) +
              ∑ j ∈ Finset.range n, ENNReal.ofReal (Real.exp (-(q * (t_pt (j + 1) : ℝ))) * δ_cash j)) := by
            rw [← Finset.mul_sum, mul_add]
      _ = ENNReal.ofReal (Real.exp (q * h)) *
            ENNReal.ofReal (DPlus D 0 ω + ∑ j ∈ Finset.range n, Real.exp (-(q * (t_pt (j + 1) : ℝ))) * δ_cash j) := by
            congr 1
            rw [← ENNReal.ofReal_sum_of_nonneg hsum_nn,
                ← ENNReal.ofReal_add hd0_nn (Finset.sum_nonneg hsum_nn)]
  have he_nn : 0 ≤ Real.exp (q * h) := (Real.exp_pos _).le
  have he1 : 1 ≤ Real.exp (q * h) := Real.one_le_exp (le_of_lt (mul_pos hq hh_pos))
  refine ⟨le_trans (mul_nonneg hs0 (le_min hS_nn hK)) hmain_real, ?_⟩
  have hmin : min (∫⁻ t in paymentTimes σ ∩ Iic T, ENNReal.ofReal (Real.exp (-(q * t))) ∂μ)
      (ENNReal.ofReal K) ≤ ENNReal.ofReal (Real.exp (q * h) * min S K) := by
    rcases le_total S K with hSK | hKS
    · rw [min_eq_left hSK]
      exact le_trans (min_le_left _ _) (by rw [ENNReal.ofReal_mul he_nn]; exact hDiv)
    · rw [min_eq_right hKS]
      exact le_trans (min_le_right _ _) (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hK he1))
  calc ENNReal.ofReal s * min (∫⁻ t in paymentTimes σ ∩ Iic T,
          ENNReal.ofReal (Real.exp (-(q * t))) ∂μ) (ENNReal.ofReal K)
      ≤ ENNReal.ofReal s * ENNReal.ofReal (Real.exp (q * h) * min S K) :=
        mul_le_mul_of_nonneg_left hmin bot_le
    _ = ENNReal.ofReal (Real.exp (q * h) * (s * min S K)) := by
        rw [← ENNReal.ofReal_mul hs0]; congr 1; ring
    _ ≤ ENNReal.ofReal (Real.exp (q * h) * Ψ) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmain_real he_nn)
    _ = ENNReal.ofReal (Real.exp (q * h)) * ENNReal.ofReal Ψ := ENNReal.ofReal_mul he_nn

private lemma capped_key (X : SpectrallyNegativeLevy P 𝓕) {q : ℝ} (hq : 0 < q)
    {w : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hw : GoodW X q w C) {x : ℝ} (hx : 0 ≤ x) (hxC : x ≤ C)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsAdmissibleLe X x (ENNReal.ofReal C) D) {T : ℝ} (hT : 0 < T)
    {K : ℝ} (hK : 0 ≤ K) {i : ℝ}
    (hI : (∫⁻ ω, min (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)) (ENNReal.ofReal K) ∂P) =
      ENNReal.ofReal i) (hi : 0 ≤ i)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (1 - ε) * i ≤ w x + ε * (2 + 2 * T) := by
  have : IsProbabilityMeasure P := X.isProbability
  obtain ⟨N, a, r, hr, _hr1, hax, hslope, hlow, hL⟩ := exists_expSum X hq hC hw hx hxC hε
  set G : ℝ → ℝ := linExt (expSum a) (C + 1) (1 - ε) with hG_def
  set F : ℝ → ℝ := fun y => G y + ε with hF_def
  have hG_le : ∀ y, y ≤ C + 1 → G y = expSum a y := fun y hy => by
    simp only [hG_def, linExt, if_pos hy]
  have hG_gt : ∀ y, C + 1 < y → G y = expSum a (C + 1) + (1 - ε) * (y - (C + 1)) :=
    fun y hy => by simp only [hG_def, linExt, if_neg (not_le.mpr hy)]
  have hF_nn : ∀ y, 0 ≤ F y := by
    intro y
    simp only [hF_def]
    rcases le_or_gt y (C + 1) with hy | hy
    · rw [hG_le y hy]; linarith [hlow y hy]
    · rw [hG_gt y hy]
      have := hlow (C + 1) le_rfl
      have : 0 ≤ (1 - ε) * (y - (C + 1)) := mul_nonneg (by linarith) (by linarith)
      linarith
  have hF_grad : ∀ u v, 0 ≤ u → u ≤ v → (1 - ε) * (v - u) ≤ F v - F u := by
    intro u v hu huv
    simp only [hF_def]
    rcases le_or_gt v (C + 1) with hv | hv
    · rw [hG_le v hv, hG_le u (le_trans huv hv)]
      have := hslope u v hu huv hv
      linarith
    · rw [hG_gt v hv]
      rcases le_or_gt u (C + 1) with hu' | hu'
      · rw [hG_le u hu']
        have := hslope u (C + 1) hu hu' le_rfl
        nlinarith
      · rw [hG_gt u hu']
        nlinarith
  obtain ⟨h₀, hh₀_pos, hstep⟩ := step_bound X hq hC hε hr a hL (1 - ε)
  obtain ⟨hR_int, hR_tend⟩ := R_rem_tendsto_zero X (x := x) (K_cap := K) hK hT hD.1.1
  obtain ⟨Mb, hMb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).exists_bound_of_continuousOn
    (expSum_contDiff a).continuous.continuousOn
  have hmesh_tend : Tendsto (fun k : ℕ => T / ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => T * (1 / 2 : ℝ) ^ k) atTop (𝓝 (T * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    rw [mul_zero] at h1
    refine h1.congr fun k => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]; push_cast; rfl
  have hexp_mesh_tend : Tendsto (fun k : ℕ => Real.exp (q * (T / ((2 ^ k : ℕ) : ℝ)))) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    exact Real.continuous_exp.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.mul hmesh_tend)
  have hk_bound : ∀ᶠ k : ℕ in atTop,
      (1 - ε) * i ≤ Real.exp (q * (T / ((2 ^ k : ℕ) : ℝ))) *
        (F x + T * (2 * ε) +
          ∫ ω, (let n : ℕ := 2 ^ k; let h := T / (n : ℝ);
            let t_pt : ℕ → ℝ≥0 := fun j => ⟨(j : ℝ) * h, by positivity⟩;
            ∑ j ∈ Finset.range n,
              (E_surv X x D (t_pt j) \ E_surv X x D (t_pt (j + 1))).indicator
                (fun ω' => min K (max 0 (D (ruinTime X x D ω').toNNReal ω' - D (t_pt j) ω'))) ω) ∂P) := by
    filter_upwards [(tendsto_order.mp hmesh_tend).2 h₀ hh₀_pos] with k hk_h₀
    set n : ℕ := 2 ^ k
    have hn_pos : 0 < n := pow_pos (by norm_num) k
    set h := T / (n : ℝ)
    have hh_pos : 0 < h := div_pos hT (by positivity)
    have hnh : (n : ℝ) * h = T := mul_div_cancel₀ T (by positivity)
    let t_pt : ℕ → ℝ≥0 := fun j => ⟨(j : ℝ) * h, by positivity⟩
    let z_clip : ℕ → Ω → ℝ := fun j ω' => min (max 0 (UPlus X x D (t_pt j) ω')) C
    let R_k : Ω → ℝ := fun ω => ∑ j ∈ Finset.range n,
      (E_surv X x D (t_pt j) \ E_surv X x D (t_pt (j + 1))).indicator
        (fun ω' => min K (max 0 (D (ruinTime X x D ω').toNNReal ω' - D (t_pt j) ω'))) ω
    let ind1 : ℕ → Ω → ℝ := fun j ω => (E_surv X x D (t_pt j)).indicator
      (fun ω' => F (z_clip j ω' + (X.X (t_pt (j + 1)) ω' - X.X (t_pt j) ω'))) ω
    let ind0 : ℕ → Ω → ℝ := fun j ω => (E_surv X x D (t_pt j)).indicator (fun ω' => F (z_clip j ω')) ω
    let Ψ_k : Ω → ℝ := fun ω =>
      F x + (∑ j ∈ Finset.range n,
        (Real.exp (-(q * (t_pt (j + 1) : ℝ))) * ind1 j ω -
          Real.exp (-(q * (t_pt j : ℝ))) * ind0 j ω)) + R_k ω
    have hpath : ∀ ω, 0 ≤ Ψ_k ω ∧
        ENNReal.ofReal (1 - ε) * min (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
          ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)) (ENNReal.ofReal K) ≤
        ENNReal.ofReal (Real.exp (q * h)) * ENNReal.ofReal (Ψ_k ω) := fun ω =>
      grid_pathwise X hq hT (by linarith) (by linarith) hK hD.1 hF_nn hF_grad hn_pos
        (fun t => UPlus_le_of_cap hC.le hD t ω)

    have hcell : ∀ j : ℕ, Integrable (ind1 j) P ∧ Integrable (ind0 j) P ∧
        (∫ ω, (Real.exp (-(q * (t_pt (j + 1) : ℝ))) * ind1 j ω -
          Real.exp (-(q * (t_pt j : ℝ))) * ind0 j ω) ∂P) ≤ h * (2 * ε) := by
      intro j
      have hlt : t_pt j < t_pt (j + 1) := by
        change (j : ℝ) * h < ((j + 1 : ℕ) : ℝ) * h
        rw [Nat.cast_add, Nat.cast_one, add_one_mul]; linarith
      have hstep_h : (t_pt (j + 1) : ℝ) - (t_pt j : ℝ) = h := by
        change ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h
        push_cast; ring
      have hEj_m : MeasurableSet (E_surv X x D (t_pt j)) :=
        (𝓕.le _) _ (E_surv_measurable_gt X x hD.1.1 hlt)
      let V : Ω → ℝ := (E_surv X x D (t_pt j)).indicator (fun _ => (1 : ℝ))
      have hV_meas : ∀ r' : ℝ≥0, t_pt j < r' → Measurable[𝓕 r'] V := fun r' hr' =>
        measurable_const.indicator (E_surv_measurable_gt X x hD.1.1 hr')
      have hZ_meas : ∀ r' : ℝ≥0, t_pt j < r' → Measurable[𝓕 r'] (z_clip j) := fun r' hr' =>
        ((measurable_const.max (((measurable_const.add
          ((X.adapted (t_pt j)).mono (𝓕.mono hr'.le) le_rfl)).sub
            (DPlus_measurable_gt hD.1.1 hr')))).min measurable_const)
      have hV01 : ∀ ω, V ω = 0 ∨ V ω = 1 := by
        intro ω; by_cases hm : ω ∈ E_surv X x D (t_pt j)
        · right; simp only [V, Set.indicator_of_mem hm]
        · left; simp only [V, Set.indicator_of_notMem hm]
      have hZbd : ∀ ω, 0 ≤ z_clip j ω ∧ z_clip j ω ≤ C := fun ω =>
        ⟨le_min (le_max_left _ _) hC.le, min_le_right _ _⟩
      obtain ⟨hint1, hineq⟩ := hstep (t_pt j) (t_pt (j + 1)) hlt (by rw [hstep_h]; exact hk_h₀)
        V (z_clip j) hV_meas hZ_meas hV01 hZbd
      rw [hstep_h] at hineq
      have hfun1 : ind1 j = fun ω => V ω * G (z_clip j ω + (X.X (t_pt (j + 1)) ω - X.X (t_pt j) ω)) +
          ε * V ω := by
        funext ω; by_cases hm : ω ∈ E_surv X x D (t_pt j)
        · simp only [ind1, V, Set.indicator_of_mem hm, hF_def]; ring
        · simp only [ind1, V, Set.indicator_of_notMem hm]; ring
      have hfun0 : ind0 j = fun ω => V ω * expSum a (z_clip j ω) + ε * V ω := by
        funext ω; by_cases hm : ω ∈ E_surv X x D (t_pt j)
        · simp only [ind0, V, Set.indicator_of_mem hm, hF_def]
          rw [hG_le _ (by linarith [(hZbd ω).2])]; ring
        · simp only [ind0, V, Set.indicator_of_notMem hm]; ring
      have hV_int : Integrable V P := (integrable_const (1 : ℝ)).indicator hEj_m
      have hVm : Measurable V := measurable_const.indicator hEj_m
      have hzm : Measurable (z_clip j) := (hZ_meas (t_pt (j + 1)) hlt).mono (𝓕.le _) le_rfl
      have hint0 : Integrable (fun ω => V ω * expSum a (z_clip j ω)) P := by
        refine (integrable_const Mb).mono'
          (hVm.mul ((expSum_contDiff a).continuous.measurable.comp hzm)).aestronglyMeasurable ?_
        filter_upwards with ω
        have hb := hMb (z_clip j ω) ⟨(hZbd ω).1, (hZbd ω).2⟩
        rcases hV01 ω with h0 | h1
        · rw [h0, zero_mul, norm_zero]; exact le_trans (norm_nonneg _) hb
        · rw [h1, one_mul]; exact hb
      have hI1 : Integrable (ind1 j) P := by rw [hfun1]; exact hint1.add (hV_int.const_mul ε)
      have hI0 : Integrable (ind0 j) P := by rw [hfun0]; exact hint0.add (hV_int.const_mul ε)
      refine ⟨hI1, hI0, ?_⟩
      have hVint_nn : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg fun ω => by
        rcases hV01 ω with hh | hh <;> simp [hh]
      rw [integral_sub (hI1.const_mul _) (hI0.const_mul _), integral_const_mul, integral_const_mul,
        hfun1, hfun0, integral_add hint1 (hV_int.const_mul ε), integral_add hint0 (hV_int.const_mul ε),
        integral_const_mul]
      have hexp_split : Real.exp (-(q * (t_pt (j + 1) : ℝ))) =
          Real.exp (-(q * (t_pt j : ℝ))) * Real.exp (-(q * h)) := by
        rw [← Real.exp_add]; congr 1; rw [← hstep_h]; ring
      rw [hexp_split]
      have he0_le1 : Real.exp (-(q * (t_pt j : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (le_of_lt hq) (t_pt j).coe_nonneg])
      have he0_nn : 0 ≤ Real.exp (-(q * (t_pt j : ℝ))) := (Real.exp_pos _).le
      have heh_le1 : Real.exp (-(q * h)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [mul_pos hq hh_pos])
      set I1 := ∫ ω, V ω * G (z_clip j ω + (X.X (t_pt (j + 1)) ω - X.X (t_pt j) ω)) ∂P
      set I0 := ∫ ω, V ω * expSum a (z_clip j ω) ∂P
      set IV := ∫ ω, V ω ∂P
      set e0 := Real.exp (-(q * (t_pt j : ℝ)))
      set eh := Real.exp (-(q * h))
      have hkey : e0 * eh * (I1 + ε * IV) - e0 * (I0 + ε * IV) =
          e0 * (eh * I1 - I0) + e0 * (ε * IV) * (eh - 1) := by ring
      rw [hkey]
      have h1 : e0 * (eh * I1 - I0) ≤ e0 * (h * (2 * ε)) := mul_le_mul_of_nonneg_left hineq he0_nn
      have h2 : e0 * (h * (2 * ε)) ≤ h * (2 * ε) := by
        have : 0 ≤ h * (2 * ε) := by positivity
        nlinarith
      have h3 : e0 * (ε * IV) * (eh - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    have hsum_int : Integrable (fun ω => ∑ j ∈ Finset.range n,
        (Real.exp (-(q * (t_pt (j + 1) : ℝ))) * ind1 j ω -
          Real.exp (-(q * (t_pt j : ℝ))) * ind0 j ω)) P :=
      integrable_finsetSum _ fun j _ => ((hcell j).1.const_mul _).sub ((hcell j).2.1.const_mul _)
    have hΨ_int : Integrable Ψ_k P := ((integrable_const (F x)).add hsum_int).add (hR_int k)
    have hΨ_eq : ∫ ω, Ψ_k ω ∂P = F x + (∑ j ∈ Finset.range n, ∫ ω,
        (Real.exp (-(q * (t_pt (j + 1) : ℝ))) * ind1 j ω -
          Real.exp (-(q * (t_pt j : ℝ))) * ind0 j ω) ∂P) + ∫ ω, R_k ω ∂P := by
      have hconst_P : ∀ c : ℝ, ∫ _, c ∂P = c := fun c => by simp
      have h1_int : Integrable (fun ω => F x + ∑ j ∈ Finset.range n,
          (Real.exp (-(q * (t_pt (j + 1) : ℝ))) * ind1 j ω -
            Real.exp (-(q * (t_pt j : ℝ))) * ind0 j ω)) P := (integrable_const (F x)).add hsum_int
      have hcell_sub_int : ∀ j : ℕ, Integrable (fun ω =>
          Real.exp (-(q * (t_pt (j + 1) : ℝ))) * ind1 j ω -
            Real.exp (-(q * (t_pt j : ℝ))) * ind0 j ω) P :=
        fun j => ((hcell j).1.const_mul _).sub ((hcell j).2.1.const_mul _)
      dsimp only [Ψ_k]
      rw [integral_add h1_int (hR_int k),
        integral_add (integrable_const (F x)) hsum_int, hconst_P,
        integral_finsetSum _ (fun j _ => hcell_sub_int j)]
    have hsum_le : (∑ j ∈ Finset.range n, ∫ ω,
        (Real.exp (-(q * (t_pt (j + 1) : ℝ))) * ind1 j ω -
          Real.exp (-(q * (t_pt j : ℝ))) * ind0 j ω) ∂P) ≤ T * (2 * ε) := by
      calc _ ≤ ∑ j ∈ Finset.range n, h * (2 * ε) := Finset.sum_le_sum fun j _ => (hcell j).2.2
        _ = T * (2 * ε) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnh]
    have hΨ_nn_int : 0 ≤ ∫ ω, Ψ_k ω ∂P := integral_nonneg fun ω => (hpath ω).1
    have he_nn : 0 ≤ Real.exp (q * h) := (Real.exp_pos _).le
    have hlint : ENNReal.ofReal ((1 - ε) * i) ≤ ENNReal.ofReal (Real.exp (q * h) * ∫ ω, Ψ_k ω ∂P) := by
      rw [ENNReal.ofReal_mul (by linarith), ← hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul he_nn]
      calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (q * h)) * ENNReal.ofReal (Ψ_k ω) ∂P :=
            lintegral_mono fun ω => (hpath ω).2
        _ = ENNReal.ofReal (Real.exp (q * h)) * ∫⁻ ω, ENNReal.ofReal (Ψ_k ω) ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (Real.exp (q * h)) * ENNReal.ofReal (∫ ω, Ψ_k ω ∂P) := by
            rw [ofReal_integral_eq_lintegral_ofReal hΨ_int
              (Eventually.of_forall fun ω => (hpath ω).1)]
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg he_nn hΨ_nn_int)).mp hlint
    refine le_trans hreal (mul_le_mul_of_nonneg_left ?_ he_nn)
    rw [hΨ_eq]
    linarith
  have hlim : Tendsto (fun k : ℕ => Real.exp (q * (T / ((2 ^ k : ℕ) : ℝ))) *
        (F x + T * (2 * ε) +
          ∫ ω, (let n : ℕ := 2 ^ k; let h := T / (n : ℝ);
            let t_pt : ℕ → ℝ≥0 := fun j => ⟨(j : ℝ) * h, by positivity⟩;
            ∑ j ∈ Finset.range n,
              (E_surv X x D (t_pt j) \ E_surv X x D (t_pt (j + 1))).indicator
                (fun ω' => min K (max 0 (D (ruinTime X x D ω').toNNReal ω' - D (t_pt j) ω'))) ω) ∂P))
      atTop (𝓝 (1 * (F x + T * (2 * ε) + 0))) :=
    hexp_mesh_tend.mul (tendsto_const_nhds.add hR_tend)
  have hfin := ge_of_tendsto hlim hk_bound
  have hFx : F x ≤ w x + 2 * ε := by
    simp only [hF_def]; rw [hG_le x (by linarith)]; linarith
  nlinarith

private lemma capped_bound (X : SpectrallyNegativeLevy P 𝓕) {q : ℝ} (hq : 0 < q)
    {w : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hw : GoodW X q w C) {x : ℝ} (hx : 0 ≤ x) (hxC : x ≤ C)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsAdmissibleLe X x (ENNReal.ofReal C) D) {T : ℝ} (hT : 0 < T)
    {K : ℝ} (hK : 0 ≤ K) :
    (∫⁻ ω, min (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)) (ENNReal.ofReal K) ∂P) ≤
      ENNReal.ofReal (w x) := by
  have : IsProbabilityMeasure P := X.isProbability
  set I := (∫⁻ ω, min (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)) (ENNReal.ofReal K) ∂P) with hI_def
  have hI_le : I ≤ ENNReal.ofReal K := by
    calc I ≤ ∫⁻ _, ENNReal.ofReal K ∂P := lintegral_mono fun ω => min_le_right _ _
      _ = ENNReal.ofReal K := by simp
  have hI_ne : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI_le
  have hI_eq : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hI_ne).symm
  set i := I.toReal
  have hi_nn : 0 ≤ i := ENNReal.toReal_nonneg
  rw [hI_eq]
  apply ENNReal.ofReal_le_ofReal
  have key : ∀ ε, 0 < ε → ε ≤ 1 / 2 → (1 - ε) * i ≤ w x + ε * (2 + 2 * T) := fun ε hε hε2 =>
    capped_key X hq hC hw hx hxC hD hT hK hI_eq hi_nn hε hε2
  apply le_of_forall_pos_le_add
  intro η hη
  set c := 2 + 2 * T + i
  have hc : 0 ≤ c := by positivity
  set ε := min (1 / 2) (η / (c + 1))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hη (by linarith))
  have h1 := key ε hε (min_le_left _ _)
  have h2 : ε * c ≤ η / (c + 1) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc
  have h3 : η / (c + 1) * c ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have h4 : i ≤ w x + ε * c := by
    have : ε * c = ε * (2 + 2 * T) + ε * i := by simp only [c]; ring
    nlinarith
  linarith

end

end GridAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

open GridAux in

theorem finite_cap_truncated (X : SpectrallyNegativeLevy P 𝓕) {q : ℝ} (hq : 0 < q)
    {w : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hw : GoodW X q w C) {x : ℝ} (hx : 0 ≤ x) (hxC : x ≤ C)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsAdmissibleLe X x (ENNReal.ofReal C) D) (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
      ENNReal.ofReal (w x) := by
  have hT1 : 0 < T + 1 := by linarith
  calc (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P)
      ≤ ∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (T + 1),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P :=
        lintegral_mono fun ω => lintegral_mono_set
          (inter_subset_inter_right _ (Iic_subset_Iic.mpr (by linarith)))
    _ ≤ ENNReal.ofReal (w x) := by
      rw [lintegral_eq_nnreal]
      refine iSup₂_le fun φ hφ => ?_
      set M : ℝ≥0 := φ.range.sup id
      have hφM : ∀ ω, φ ω ≤ M := fun ω => Finset.le_sup (f := id) (φ.mem_range_self ω)
      rw [← SimpleFunc.lintegral_eq_lintegral]
      calc ∫⁻ ω, (φ.map ((↑) : ℝ≥0 → ℝ≥0∞)) ω ∂P
          ≤ ∫⁻ ω, min (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (T + 1),
              ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω))
              (ENNReal.ofReal (M : ℝ)) ∂P := by
            refine lintegral_mono fun ω => ?_
            rw [SimpleFunc.map_apply, ENNReal.ofReal_coe_nnreal]
            exact le_min (hφ ω) (ENNReal.coe_le_coe.mpr (hφM ω))
        _ ≤ ENNReal.ofReal (w x) := capped_bound X hq hC hw hx hxC hD hT1 M.coe_nonneg

end AD3
end


section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AD3
open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem finite_cap (X : SpectrallyNegativeLevy P 𝓕) {q : ℝ} (hq : 0 < q)
    {w : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hw : GoodW X q w C) {x : ℝ} (hx : 0 ≤ x) (hxC : x ≤ C)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsAdmissibleLe X x (ENNReal.ofReal C) D) :
    dividendValue X q x D ≤ ENNReal.ofReal (w x) := by
  refine dividendValue_le_of_uniform_truncated_bounds X q x D hD.1 _ (fun n => ?_)
  exact finite_cap_truncated X hq hC hw hx hxC hD (n : ℝ) (Nat.cast_nonneg n)

private lemma tc_path_bdd (X : SpectrallyNegativeLevy P 𝓕) (ω : Ω) (t : ℝ≥0) :
    ∃ B, ∀ v ∈ Icc (0 : ℝ≥0) t, X.X v ω ≤ B := by
  have key : BddAbove ((fun s => X.X s ω) '' Icc 0 t) := by
    refine (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).induction_on
      (p := fun S => BddAbove ((fun s => X.X s ω) '' S)) ?_ ?_ ?_ ?_
    · simp
    · intro s u hsu hu
      exact hu.mono (image_mono hsu)
    · intro s u hs hu
      rw [image_union]
      exact hs.union hu
    · intro x _
      obtain ⟨B1, h1⟩ : ∃ B1, ∀ᶠ s in 𝓝[<] x, X.X s ω ≤ B1 := by
        rcases eq_or_ne x 0 with rfl | hx
        · refine ⟨0, ?_⟩
          have : Iio (0 : ℝ≥0) = ∅ := by ext; simp
          rw [this, nhdsWithin_empty]
          exact Filter.eventually_bot
        · obtain ⟨l, hl⟩ := X.leftLim ω x (pos_iff_ne_zero.2 hx)
          exact ⟨l + 1, hl.eventually (eventually_le_nhds (by linarith))⟩
      have h2 : ∀ᶠ s in 𝓝[≥] x, X.X s ω ≤ X.X x ω + 1 :=
        (X.rightCont ω x).eventually (eventually_le_nhds (by linarith))
      refine ⟨{s | X.X s ω ≤ max B1 (X.X x ω + 1)}, nhdsWithin_le_nhds ?_, ?_⟩
      · rw [← nhdsLT_sup_nhdsGE]
        exact Filter.eventually_sup.2 ⟨h1.mono fun s hs => le_max_of_le_left hs,
          h2.mono fun s hs => le_max_of_le_right hs⟩
      · exact ⟨max B1 (X.X x ω + 1), by rintro _ ⟨s, hs, rfl⟩; exact hs⟩
  obtain ⟨B, hB⟩ := key
  exact ⟨B, fun v hv => hB ⟨v, hv, rfl⟩⟩

private lemma tc_bddAbove (X : SpectrallyNegativeLevy P 𝓕) (ω : Ω) (t : ℝ≥0) :
    BddAbove (range fun s : Icc (0 : ℝ≥0) t => X.X s.1 ω) := by
  obtain ⟨B, hB⟩ := tc_path_bdd X ω t
  exact ⟨B, by rintro _ ⟨s, rfl⟩; exact hB s.1 s.2⟩

private lemma tc_R_zero (X : SpectrallyNegativeLevy P 𝓕) (c : ℝ) (ω : Ω) :
    barrierStrategy X c c 0 ω = 0 := by
  simp [barrierStrategy]

private lemma tc_R_pos (X : SpectrallyNegativeLevy P 𝓕) (c : ℝ) (ω : Ω) {t : ℝ≥0} (ht : t ≠ 0) :
    barrierStrategy X c c t ω = max 0 (⨆ s : Icc (0 : ℝ≥0) t, X.X s ω) := by
  simp [barrierStrategy, ht]

private lemma tc_R_ge (X : SpectrallyNegativeLevy P 𝓕) (c : ℝ) (ω : Ω) {t : ℝ≥0} (ht : t ≠ 0) :
    X.X t ω ≤ barrierStrategy X c c t ω := by
  rw [tc_R_pos X c ω ht]
  exact le_max_of_le_right (le_ciSup (tc_bddAbove X ω t) ⟨t, zero_le, le_rfl⟩)

private lemma tc_R_le (X : SpectrallyNegativeLevy P 𝓕) (c : ℝ) (ω : Ω) {t : ℝ≥0} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ s ≤ t, X.X s ω ≤ K) : barrierStrategy X c c t ω ≤ K := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [tc_R_zero]; exact hK
  · rw [tc_R_pos X c ω ht]
    have : Nonempty (Icc (0 : ℝ≥0) t) := ⟨⟨0, le_rfl, zero_le⟩⟩
    exact max_le hK (ciSup_le fun s => h s.1 s.2.2)

private lemma tc_R_mono (X : SpectrallyNegativeLevy P 𝓕) (c : ℝ) (ω : Ω) :
    Monotone (fun t => barrierStrategy X c c t ω) := by
  intro s t hst
  show barrierStrategy X c c s ω ≤ barrierStrategy X c c t ω
  rcases eq_or_ne s 0 with rfl | hs
  · rw [tc_R_zero]
    rcases eq_or_ne t 0 with rfl | ht
    · rw [tc_R_zero]
    · rw [tc_R_pos X c ω ht]; exact le_max_left _ _
  · have ht : t ≠ 0 := fun h => hs (le_antisymm (h ▸ hst) zero_le)
    rw [tc_R_pos X c ω hs, tc_R_pos X c ω ht]
    have : Nonempty (Icc (0 : ℝ≥0) s) := ⟨⟨0, le_rfl, zero_le⟩⟩
    exact max_le_max le_rfl (ciSup_le fun v =>
      le_ciSup (tc_bddAbove X ω t) (⟨v.1, v.2.1, v.2.2.trans hst⟩ : Icc (0 : ℝ≥0) t))

private lemma tc_R_leftCont (X : SpectrallyNegativeLevy P 𝓕) (c : ℝ) (ω : Ω) (t : ℝ≥0) :
    ContinuousWithinAt (fun s => barrierStrategy X c c s ω) (Iic t) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have : Iic (0 : ℝ≥0) = {0} := by ext; simp
    rw [this]
    exact continuousWithinAt_singleton
  obtain ⟨B, hB⟩ := tc_path_bdd X ω t
  set M : ℝ≥0 → ℝ := fun s => ⨆ v : Icc (0 : ℝ≥0) s, X.X v ω with hMdef
  have hne : ∀ s : ℝ≥0, Nonempty (Icc (0 : ℝ≥0) s) := fun s => ⟨⟨0, le_rfl, zero_le⟩⟩
  have bddS : ∀ s ≤ t, BddAbove (range fun v : Icc (0 : ℝ≥0) s => X.X v ω) := by
    intro s hs
    refine ⟨B, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hB v ⟨v.2.1, v.2.2.trans hs⟩
  have Mle : ∀ s ≤ t, M s ≤ M t := by
    intro s hs
    have := hne s
    exact ciSup_le fun v => le_ciSup (bddS t le_rfl) (⟨v, v.2.1, v.2.2.trans hs⟩ : Icc (0 : ℝ≥0) t)
  have fval : ∀ s : ℝ≥0, s ≠ 0 → barrierStrategy X c c s ω = max 0 (M s) := by
    intro s hs
    simp [barrierStrategy, hs, M]
  have f0 : barrierStrategy X c c 0 ω = 0 := by simp [barrierStrategy]
  have fnn : ∀ s, 0 ≤ barrierStrategy X c c s ω := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · rw [f0]
    · rw [fval s hs]; exact le_max_left _ _
  have fle : ∀ s ≤ t, barrierStrategy X c c s ω ≤ max 0 (M t) := by
    intro s hs
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [f0]; exact le_max_left _ _
    · rw [fval s hs0]; exact max_le_max le_rfl (Mle s hs)
  rw [ContinuousWithinAt, fval t ht]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_max_iff.1 ha with h0 | hM
    · exact Filter.Eventually.of_forall fun s => lt_of_lt_of_le h0 (fnn s)
    · have := hne t
      obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup hM
      obtain ⟨w, hwt, hw⟩ : ∃ w < t, a < X.X w ω := by
        rcases lt_or_eq_of_le u.2.2 with h | h
        · exact ⟨u, h, hu⟩
        · have htpos : 0 < t := pos_iff_ne_zero.2 ht
          obtain ⟨l, hl⟩ := X.leftLim ω t htpos
          have hXl := X.noPosJumps ω t l htpos hl
          have hu' : a < X.X t ω := by rw [← h]; exact hu
          have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
          have hev : ∀ᶠ s in 𝓝[<] t, a < X.X s ω :=
            hl.eventually (eventually_gt_nhds (by linarith))
          obtain ⟨w, hw1, hw2⟩ := (hev.and self_mem_nhdsWithin).exists
          exact ⟨w, hw2, hw1⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hwt), self_mem_nhdsWithin]
        with s hs hst
      have hs0 : s ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ w) hs)
      rw [fval s hs0]
      refine lt_of_lt_of_le hw (le_trans ?_ (le_max_right _ _))
      exact le_ciSup (bddS s hst) (⟨w, zero_le, le_of_lt hs⟩ : Icc (0 : ℝ≥0) s)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact lt_of_le_of_lt (fle s hs) hb

private lemma tc_runSup_cont (g : ℝ≥0 → ℝ) (hg : ∀ t, ContinuousWithinAt g (Ici t) t)
    (t : ℝ≥0) :
    ContinuousWithinAt (fun s => ⨆ u : Icc (0:ℝ≥0) s, g u) (Ici t) t := by
  by_cases hb : BddAbove (range fun u : Icc (0:ℝ≥0) t => g u)
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuousWithinAt_iff.mp (hg t) (ε/2) (by linarith)
    refine ⟨δ, hδ, fun {s} hs hst => ?_⟩
    have hts : t ≤ s := hs
    have hbound : ∀ u : Icc (0:ℝ≥0) s, g u ≤ (⨆ u : Icc (0:ℝ≥0) t, g u) + ε/2 := by
      rintro ⟨u, hu0, hus⟩
      rcases le_total u t with hut | htu
      · have := le_ciSup (f := fun u : Icc (0:ℝ≥0) t => g u) hb ⟨u, ⟨hu0, hut⟩⟩
        simp only at this ⊢
        linarith
      · have hd : dist u t < δ := by
          have h1 : (t:ℝ) ≤ u := by exact_mod_cast htu
          have h2 : (u:ℝ) ≤ s := by exact_mod_cast hus
          rw [NNReal.dist_eq] at hst ⊢
          rw [abs_of_nonneg (by linarith)] at hst ⊢
          linarith
        have := hδε htu hd
        rw [Real.dist_eq, abs_lt] at this
        have hgt : g t ≤ ⨆ u : Icc (0:ℝ≥0) t, g u :=
          le_ciSup (f := fun u : Icc (0:ℝ≥0) t => g u) hb ⟨t, ⟨zero_le, le_rfl⟩⟩
        simp only
        linarith [this.2]
    have hbs : BddAbove (range fun u : Icc (0:ℝ≥0) s => g u) :=
      ⟨_, by rintro _ ⟨u, rfl⟩; exact hbound u⟩
    have hle : (⨆ u : Icc (0:ℝ≥0) s, g u) ≤ (⨆ u : Icc (0:ℝ≥0) t, g u) + ε/2 := by
      have : Nonempty (Icc (0:ℝ≥0) s) := ⟨⟨0, le_rfl, zero_le⟩⟩
      exact ciSup_le hbound
    have hge : (⨆ u : Icc (0:ℝ≥0) t, g u) ≤ (⨆ u : Icc (0:ℝ≥0) s, g u) := by
      have : Nonempty (Icc (0:ℝ≥0) t) := ⟨⟨0, le_rfl, zero_le⟩⟩
      exact ciSup_le fun u =>
        le_ciSup_of_le hbs ⟨u.1, u.2.1, u.2.2.trans hts⟩ le_rfl
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hc : ∀ s, t ≤ s → (⨆ u : Icc (0:ℝ≥0) s, g u) = 0 := by
      intro s hs
      apply Real.iSup_of_not_bddAbove
      rintro ⟨M, hM⟩
      apply hb
      refine ⟨M, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact hM ⟨⟨u.1, u.2.1, u.2.2.trans hs⟩, rfl⟩
    have h0 : ContinuousWithinAt (fun _ : ℝ≥0 => (0:ℝ)) (Ici t) t := continuousWithinAt_const
    exact h0.congr (fun s hs => hc s hs) (hc t le_rfl)

private lemma tc_R_rightCont (X : SpectrallyNegativeLevy P 𝓕) (c : ℝ) (ω : Ω) (t : ℝ≥0) :
    ContinuousWithinAt (fun s => barrierStrategy X c c s ω) (Ici t) t := by
  have hD : (fun s => barrierStrategy X c c s ω) =
      fun s => max 0 (⨆ u : Icc (0:ℝ≥0) s, X.X u ω) := by
    funext s
    unfold barrierStrategy
    split_ifs with h
    · subst h
      have hu : ∀ u : Icc (0:ℝ≥0) 0, X.X u ω = 0 := fun u => by
        have : (u:ℝ≥0) = 0 := le_antisymm u.2.2 u.2.1
        rw [this, X.X_zero]
      have : Nonempty (Icc (0:ℝ≥0) 0) := ⟨⟨0, le_rfl, le_rfl⟩⟩
      have : (⨆ u : Icc (0:ℝ≥0) 0, X.X u ω) = 0 := by
        simp only [hu, ciSup_const]
      rw [this, max_self]
    · simp
  rw [hD]
  exact (continuous_const.max continuous_id).continuousAt.comp_continuousWithinAt
    (tc_runSup_cont _ (X.rightCont ω) t)

private lemma tc_dense_sup (f : ℝ≥0 → ℝ)
    (hr : ∀ u, ContinuousWithinAt f (Ici u) u)
    (S : Set ℝ≥0) (hS : Dense S) (h0 : (0 : ℝ≥0) ∈ S)
    (t : ℝ≥0)
    (hb : BddAbove (Set.range
      (fun s : Set.Icc (0 : ℝ≥0) t => f s.1))) :
    (⨆ s : Set.Icc (0 : ℝ≥0) t, f s.1) =
      max (⨆ s : {s : ℝ≥0 // s ∈ S ∧ s ≤ t}, f s.1) (f t) := by
  classical
  letI : Nonempty (Set.Icc (0 : ℝ≥0) t) :=
    ⟨⟨0, ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ t)⟩⟩⟩
  letI : Nonempty {s : ℝ≥0 // s ∈ S ∧ s ≤ t} :=
    ⟨⟨0, ⟨h0, (zero_le : (0 : ℝ≥0) ≤ t)⟩⟩⟩
  have hsamp : BddAbove (Set.range
      (fun s : {s : ℝ≥0 // s ∈ S ∧ s ≤ t} => f s.1)) := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨M, ?_⟩
    rintro y ⟨s, rfl⟩
    exact hM ⟨⟨s.1, ⟨(zero_le : (0 : ℝ≥0) ≤ s.1), s.2.2⟩⟩, rfl⟩
  let B : ℝ := ⨆ s : {s : ℝ≥0 // s ∈ S ∧ s ≤ t}, f s.1
  have hall (u : Set.Icc (0 : ℝ≥0) t) : f u.1 ≤ max B (f t) := by
    rcases eq_or_lt_of_le u.2.2 with heq | hlt
    · rw [heq]
      exact le_max_right _ _
    · obtain ⟨v, -, hv, hvlim⟩ :=
        hS.exists_seq_strictAnti_tendsto_of_lt hlt
      have hwithin : Tendsto v atTop (𝓝[Ici u.1] u.1) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨hvlim, ?_⟩
        exact Filter.Eventually.of_forall
          (fun n => (hv n).1.1.le)
      have hflim : Tendsto (fun n => f (v n)) atTop (𝓝 (f u.1)) :=
        (hr u.1).tendsto.comp hwithin
      have hu_le_B : f u.1 ≤ B := by
        apply isClosed_Iic.mem_of_tendsto hflim
        exact Filter.Eventually.of_forall (fun n => by
          change f (v n) ≤ B
          exact le_ciSup hsamp
            ⟨v n, ⟨(hv n).2, (hv n).1.2.le⟩⟩)
      exact hu_le_B.trans (le_max_left _ _)
  apply le_antisymm
  · exact ciSup_le hall
  · refine max_le ?_ ?_
    · exact ciSup_le (fun s => le_ciSup hb
        ⟨s.1, ⟨(zero_le : (0 : ℝ≥0) ≤ s.1), s.2.2⟩⟩)
    · exact le_ciSup hb
        ⟨t, ⟨(zero_le : (0 : ℝ≥0) ≤ t), le_rfl⟩⟩

private lemma tc_R_adapted (X : SpectrallyNegativeLevy P 𝓕) (c : ℝ) :
    Adapted 𝓕 (barrierStrategy X c c) := by
  obtain ⟨S, hSCount, hSDense, hSBot, _⟩ := exists_countable_dense_bot_top (ℝ≥0)
  have h0 : (0 : ℝ≥0) ∈ S := hSBot 0 (fun v => (zero_le : (0 : ℝ≥0) ≤ v))
  intro t
  by_cases ht : t = 0
  · subst t
    have heq0 : barrierStrategy X c c 0 = (fun _ : Ω => (0 : ℝ)) := by
      funext ω; exact tc_R_zero X c ω
    rw [heq0]
    exact measurable_const
  · have hst : ({s : ℝ≥0 | s ∈ S ∧ s ≤ t}).Countable :=
      hSCount.mono (by intro s hs; exact hs.1)
    letI : Countable {s : ℝ≥0 // s ∈ S ∧ s ≤ t} := hst.to_subtype
    have hsup : Measurable[𝓕 t]
        (fun ω => ⨆ s : {s : ℝ≥0 // s ∈ S ∧ s ≤ t}, X.X s.1 ω) :=
      Measurable.iSup fun s => X.adapted.measurable_le s.2.2
    have heq : barrierStrategy X c c t = (fun ω => max 0
        (max (⨆ s : {s : ℝ≥0 // s ∈ S ∧ s ≤ t}, X.X s.1 ω) (X.X t ω))) := by
      funext ω
      rw [tc_R_pos X c ω ht]
      congr 1
      exact tc_dense_sup (fun u => X.X u ω) (X.rightCont ω) S hSDense h0 t (tc_bddAbove X ω t)
    rw [heq]
    exact measurable_const.max (hsup.max (X.adapted t))

private lemma tc_D_nonneg {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (t : ℝ≥0) (ω : Ω) :
    0 ≤ D t ω := by
  rw [← hD.1 ω]
  exact hD.2.1 ω zero_le

private lemma tc_bddBelow {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (t : ℝ≥0) (ω : Ω) :
    BddBelow (Set.range fun s : Ioi t => D s ω) :=
  ⟨0, by rintro _ ⟨s, rfl⟩; exact tc_D_nonneg hD s.1 ω⟩

private lemma tc_D_le_rightLimit {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (t : ℝ≥0)
    (ω : Ω) : D t ω ≤ rightLimit D t ω := by
  have : Nonempty (Ioi t) := ⟨⟨t + 1, lt_add_of_pos_right t zero_lt_one⟩⟩
  exact le_ciInf fun s => hD.2.1 ω (le_of_lt s.2)

private lemma tc_rightLimit_le {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) {t s : ℝ≥0}
    (hts : t < s) (ω : Ω) : rightLimit D t ω ≤ D s ω :=
  ciInf_le (tc_bddBelow hD t ω) ⟨s, hts⟩

private lemma tc_stieltjes {D : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D) (ω : Ω) :
    ∃ hf : Monotone (fun t : ℝ => D t.toNNReal ω),
      dividendMeasure D ω = hf.stieltjesFunction.measure ∧
      (∀ t < 0, hf.stieltjesFunction t = 0) ∧
      (∀ t : ℝ≥0, hf.stieltjesFunction (t : ℝ) = rightLimit D t ω) := by
  have hf : Monotone (fun t : ℝ => D t.toNNReal ω) :=
    fun a b hab => hD.2.1 ω (Real.toNNReal_mono hab)
  refine ⟨hf, dif_pos hf, ?_, ?_⟩
  · intro t ht
    rw [Monotone.stieltjesFunction_eq]
    apply rightLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact ((congrArg (fun u => D u ω) (Real.toNNReal_of_nonpos (le_of_lt hs.2))).trans
      (hD.1 ω)).symm
  · intro t
    rw [Monotone.stieltjesFunction_eq]
    apply rightLim_eq_of_tendsto
    rw [tendsto_order]
    constructor
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hyt : t < y.toNNReal := by
        rw [← NNReal.coe_lt_coe,
          Real.coe_toNNReal y (le_trans t.coe_nonneg (le_of_lt (mem_Ioi.mp hy)))]
        exact mem_Ioi.mp hy
      exact lt_of_lt_of_le hb (ciInf_le (tc_bddBelow hD t ω) ⟨y.toNNReal, hyt⟩)
    · intro b hb
      have : Nonempty (Ioi t) := ⟨⟨t + 1, lt_add_of_pos_right t zero_lt_one⟩⟩
      obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt hb
      have hts : (t : ℝ) < (s.1 : ℝ) := s.2
      filter_upwards [Ioo_mem_nhdsGT hts] with y hy
      have hys : y.toNNReal ≤ s.1 := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal y (le_trans t.coe_nonneg (le_of_lt hy.1))]
        exact le_of_lt hy.2
      exact lt_of_le_of_lt (hD.2.1 ω hys) hs

private lemma tc_rightLimit_le_of_agree {D D' : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D)
    (hD' : IsDividendStrategy 𝓕 D') (ω : Ω) {N t : ℝ≥0} (htN : t < N)
    (hag : ∀ s ≤ N, D s ω = D' s ω) : rightLimit D t ω ≤ rightLimit D' t ω := by
  have : Nonempty (Ioi t) := ⟨⟨N, htN⟩⟩
  refine le_ciInf fun s => ?_
  rcases le_total (s : ℝ≥0) N with h | h
  · rw [← hag s h]; exact tc_rightLimit_le hD s.2 ω
  · calc rightLimit D t ω ≤ D N ω := tc_rightLimit_le hD htN ω
      _ = D' N ω := hag N le_rfl
      _ ≤ D' s ω := hD'.2.1 ω h

private lemma tc_measure_restrict_eq {D D' : ℝ≥0 → Ω → ℝ} (hD : IsDividendStrategy 𝓕 D)
    (hD' : IsDividendStrategy 𝓕 D') (ω : Ω) {N : ℝ≥0} {n : ℝ} (hn : n < N)
    (hag : ∀ s ≤ N, D s ω = D' s ω) :
    (dividendMeasure D ω).restrict (Iic n) = (dividendMeasure D' ω).restrict (Iic n) := by
  obtain ⟨hf, hm, hneg, hnn⟩ := tc_stieltjes hD ω
  obtain ⟨hf', hm', hneg', hnn'⟩ := tc_stieltjes hD' ω
  have hFG : ∀ t : ℝ, t < N → hf.stieltjesFunction t = hf'.stieltjesFunction t := by
    intro t ht
    rcases lt_or_ge t 0 with h0 | h0
    · rw [hneg t h0, hneg' t h0]
    · have e1 := hnn t.toNNReal
      have e2 := hnn' t.toNNReal
      rw [Real.coe_toNNReal t h0] at e1 e2
      have htN : t.toNNReal < N := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t h0]; exact ht
      rw [e1, e2]
      exact le_antisymm (tc_rightLimit_le_of_agree hD hD' ω htN hag)
        (tc_rightLimit_le_of_agree hD' hD ω htN fun s hs => (hag s hs).symm)
  have hlim : ∀ (F : StieltjesFunction ℝ), (∀ t < 0, F t = 0) → Tendsto F atBot (𝓝 0) := by
    intro F hF
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with t ht
    exact (hF t ht).symm
  have l1 := hlim _ hneg
  have l2 := hlim _ hneg'
  rw [hm, hm']
  haveI : IsFiniteMeasure (hf.stieltjesFunction.measure.restrict (Iic n)) :=
    ⟨by rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Iic _ l1]
        exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    Iic_inter_Iic, StieltjesFunction.measure_Iic _ l1, StieltjesFunction.measure_Iic _ l2,
    hFG _ (lt_of_le_of_lt inf_le_right hn)]

private lemma tc_min_ruin_le (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ) {D D' : ℝ≥0 → Ω → ℝ}
    (ω : Ω) {N : ℝ≥0} (hag : ∀ s ≤ N, D s ω = D' s ω) :
    min (ruinTime X x D ω) (N : ℝ≥0∞) ≤ ruinTime X x D' ω := by
  unfold ruinTime
  refine le_iInf₂ fun s hs => ?_
  rcases le_total s N with h | h
  · refine min_le_of_left_le (iInf₂_le s ?_)
    simpa [riskProcess, hag s h] using hs
  · exact min_le_of_right_le (by exact_mod_cast h)

private lemma tc_payoff_eq (X : SpectrallyNegativeLevy P 𝓕) (q x : ℝ) {D D' : ℝ≥0 → Ω → ℝ}
    (hD : IsDividendStrategy 𝓕 D) (hD' : IsDividendStrategy 𝓕 D') (ω : Ω) {N : ℝ≥0} {n : ℝ}
    (hn0 : 0 ≤ n) (hn : n < N) (hag : ∀ s ≤ N, D s ω = D' s ω) :
    (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic n,
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)) =
      ∫⁻ t in paymentTimes (ruinTime X x D' ω) ∩ Iic n,
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D' ω) := by
  have m1 := tc_min_ruin_le X x ω hag
  have m2 := tc_min_ruin_le X x ω (D := D') (D' := D) fun s hs => (hag s hs).symm
  have key : ∀ t : ℝ, t ≤ n → (ENNReal.ofReal t < ruinTime X x D ω ↔
      ENNReal.ofReal t < ruinTime X x D' ω) := by
    intro t ht
    have hNpos : (0:ℝ) < N := lt_of_le_of_lt hn0 hn
    have htN : ENNReal.ofReal t < (N : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hNpos).2 (by linarith)
    constructor
    · intro h; exact lt_of_lt_of_le (lt_min h htN) m1
    · intro h; exact lt_of_lt_of_le (lt_min h htN) m2
  have hset : paymentTimes (ruinTime X x D ω) ∩ Iic n =
      paymentTimes (ruinTime X x D' ω) ∩ Iic n := by
    ext t
    simp only [paymentTimes, mem_inter_iff, mem_setOf_eq, mem_Iic]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨⟨h0, h1.imp_right (key t h2).1⟩, h2⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨⟨h0, h1.imp_right (key t h2).2⟩, h2⟩
  rw [hset, ← Measure.restrict_restrict' measurableSet_Iic,
    ← Measure.restrict_restrict' measurableSet_Iic, tc_measure_restrict_eq hD hD' ω hn hag]

private lemma tc_capped_admissible (X : SpectrallyNegativeLevy P 𝓕) {x : ℝ} (hx : 0 ≤ x)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsAdmissible X x D) {K : ℝ} (hK : 0 < K) :
    IsAdmissibleLe X x (ENNReal.ofReal (x + K))
      (fun t ω => max (D t ω) (barrierStrategy X 0 0 t ω - K)) := by
  set D' : ℝ≥0 → Ω → ℝ := fun t ω => max (D t ω) (barrierStrategy X 0 0 t ω - K) with hD'def
  have hDs := hD.1
  have hstrat : IsDividendStrategy 𝓕 D' := by
    refine ⟨fun ω => ?_, fun ω s t hst => ?_, fun ω t => ?_, fun t => ?_⟩
    · simp only [hD'def, hDs.1 ω, tc_R_zero]
      exact max_eq_left (by linarith)
    · exact max_le_max (hDs.2.1 ω hst) (sub_le_sub_right (tc_R_mono X 0 ω hst) K)
    · exact (hDs.2.2.1 ω t).max ((tc_R_leftCont X 0 ω t).sub continuousWithinAt_const)
    · exact (hDs.2.2.2 t).max ((tc_R_adapted X 0 t).sub_const K)
  have hDD' : ∀ t ω, D t ω ≤ D' t ω := fun t ω => le_max_left _ _
  have hRD' : ∀ t ω, barrierStrategy X 0 0 t ω - K ≤ D' t ω := fun t ω => le_max_right _ _
  have hruin : ∀ ω, ruinTime X x D' ω ≤ ruinTime X x D ω := by
    intro ω
    unfold ruinTime
    refine le_iInf₂ fun s hs => iInf₂_le s ?_
    simp only [riskProcess] at hs ⊢
    linarith [hDD' s ω]
  refine ⟨⟨hstrat, fun ω t ht => ?_⟩, fun ω t ht => ?_⟩
  · have hU0 : 0 ≤ riskProcess X x D' t ω := by
      rcases ht with rfl | ht
      · simp only [riskProcess, X.X_zero, hstrat.1 ω]; linarith
      · by_contra hneg
        push_neg at hneg
        exact absurd ht (not_lt.2 (iInf₂_le t hneg))
    have hDlump : rightLimit D t ω ≤ x + X.X t ω := by
      have := hD.2 ω t (ht.imp_right fun h => lt_of_lt_of_le h (hruin ω))
      simp only [riskProcess] at this; linarith
    have hRL : rightLimit D' t ω ≤ max (rightLimit D t ω) (barrierStrategy X 0 0 t ω - K) := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hne : Nonempty (Ioi t) := ⟨⟨t + 1, lt_add_of_pos_right t zero_lt_one⟩⟩
      have hlt : (⨅ s : Ioi t, D s ω) < rightLimit D t ω + ε := by
        unfold rightLimit; exact lt_add_of_pos_right _ hε
      obtain ⟨s1, hs1⟩ := exists_lt_of_ciInf_lt hlt
      have hev : ∀ᶠ s in 𝓝[≥] t,
          barrierStrategy X 0 0 s ω < barrierStrategy X 0 0 t ω + ε :=
        (tc_R_rightCont X 0 ω t).eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
      obtain ⟨s2, hts2, hs2u⟩ := exists_between (mem_Ioi.1 hu)
      have hts : t < min s1.1 s2 := lt_min s1.2 hts2
      have h1 : D (min s1.1 s2) ω ≤ D s1 ω := hDs.2.1 ω (min_le_left _ _)
      have h2 : barrierStrategy X 0 0 (min s1.1 s2) ω < barrierStrategy X 0 0 t ω + ε :=
        hsub ⟨le_of_lt hts, lt_of_le_of_lt (min_le_right _ _) hs2u⟩
      have m1 := le_max_left (rightLimit D t ω) (barrierStrategy X 0 0 t ω - K)
      have m2 := le_max_right (rightLimit D t ω) (barrierStrategy X 0 0 t ω - K)
      calc rightLimit D' t ω ≤ D' (min s1.1 s2) ω := tc_rightLimit_le hstrat hts ω
        _ < max (rightLimit D t ω) (barrierStrategy X 0 0 t ω - K) + ε := by
          refine max_lt ?_ ?_
          · linarith
          · linarith
    have hDt := hDD' t ω
    have hRt := hRD' t ω
    simp only [riskProcess] at hU0 ⊢
    rcases le_total (rightLimit D t ω) (barrierStrategy X 0 0 t ω - K) with h | h
    · rw [max_eq_right h] at hRL; linarith
    · rw [max_eq_left h] at hRL; linarith
  · have ht0 : t ≠ 0 := ne_of_gt ht
    have hXR := tc_R_ge X 0 ω ht0
    have hRt := hRD' t ω
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [riskProcess]
    linarith

private lemma tc_good_meas (X : SpectrallyNegativeLevy P 𝓕) (N : ℝ≥0) (K : ℝ) :
    MeasurableSet {ω | (∀ r : {r : ℚ // 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ N},
      X.X (Real.toNNReal (r.1 : ℝ)) ω ≤ K) ∧ X.X N ω ≤ K} := by
  have hm : ∀ s : ℝ≥0, Measurable (X.X s) := fun s => (X.adapted s).mono (𝓕.le s) le_rfl
  rw [setOf_and, setOf_forall]
  exact (MeasurableSet.iInter fun r => measurableSet_le (hm _) measurable_const).inter
    (measurableSet_le (hm _) measurable_const)

private lemma tc_good_all (X : SpectrallyNegativeLevy P 𝓕) {N : ℝ≥0} {K : ℝ} {ω : Ω}
    (h : (∀ r : {r : ℚ // 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ N},
      X.X (Real.toNNReal (r.1 : ℝ)) ω ≤ K) ∧ X.X N ω ≤ K) :
    ∀ s ≤ N, X.X s ω ≤ K := by
  intro s hs
  rcases eq_or_lt_of_le hs with rfl | hsN
  · exact h.2
  by_contra hlt
  push_neg at hlt
  have hev : ∀ᶠ u in 𝓝[≥] s, K < X.X u ω :=
    (X.rightCont ω s).eventually (eventually_gt_nhds hlt)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hlt2 : (s : ℝ) < min (u : ℝ) (N : ℝ) :=
    lt_min (by exact_mod_cast hu) (by exact_mod_cast hsN)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt2
  have hr0 : (0 : ℝ) ≤ r := le_trans s.coe_nonneg hr1.le
  have hmem : Real.toNNReal r ∈ Ico s u := by
    constructor
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr1.le
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0]
      exact lt_of_lt_of_le hr2 (min_le_left _ _)
  have h1 : K < X.X (Real.toNNReal r) ω := hsub hmem
  have h2 := h.1 ⟨r, hr0, le_trans hr2.le (min_le_right _ _)⟩
  exact absurd h2 (not_le.2 h1)

theorem top_cap (X : SpectrallyNegativeLevy P 𝓕) {q : ℝ} (hq : 0 < q)
    {w : ℝ → ℝ} (hw : ∀ C : ℝ, 0 < C → GoodW X q w C) {x : ℝ} (hx : 0 ≤ x)
    {D : ℝ≥0 → Ω → ℝ} (hD : IsAdmissible X x D) :
    dividendValue X q x D ≤ ENNReal.ofReal (w x) := by
  refine dividendValue_le_of_uniform_truncated_bounds X q x D hD _ (fun n => ?_)
  set N : ℝ≥0 := (n : ℝ≥0) + 1 with hN
  have hnN : (n : ℝ) < (N : ℝ) := by rw [hN]; push_cast; linarith
  set f : Ω → ℝ≥0∞ := fun ω => ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (n : ℝ),
    ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) with hf
  set A : ℕ → Set Ω := fun k => {ω | (∀ r : {r : ℚ // 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ N},
      X.X (Real.toNNReal (r.1 : ℝ)) ω ≤ (k : ℝ) + 1) ∧ X.X N ω ≤ (k : ℝ) + 1} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k => tc_good_meas X N _
  have hAmono : Monotone A := by
    intro k k' hkk' ω hω
    have hk : (k : ℝ) + 1 ≤ (k' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkk' 1
    exact ⟨fun r => (hω.1 r).trans hk, hω.2.trans hk⟩
  have hAcover : ∀ ω, ∃ k, ω ∈ A k := by
    intro ω
    obtain ⟨B, hB⟩ := tc_path_bdd X ω N
    have hBk : B ≤ ((⌈B⌉₊ : ℕ) : ℝ) + 1 := (Nat.le_ceil B).trans (by linarith)
    refine ⟨⌈B⌉₊, fun r => (hB _ ⟨zero_le, ?_⟩).trans hBk, (hB N ⟨zero_le, le_rfl⟩).trans hBk⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.2.1]
    exact r.2.2
  have hk : ∀ k : ℕ, ∫⁻ ω, (A k).indicator f ω ∂P ≤ ENNReal.ofReal (w x) := by
    intro k
    have hK : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hadm := tc_capped_admissible X hx hD hK
    have hL : 0 < x + ((k : ℝ) + 1) := by linarith
    have hbound := finite_cap_truncated X hq hL (hw _ hL) hx (by linarith) hadm (n : ℝ)
      (Nat.cast_nonneg n)
    refine le_trans (lintegral_mono fun ω => ?_) hbound
    by_cases hω : ω ∈ A k
    · rw [indicator_of_mem hω]
      refine le_of_eq (tc_payoff_eq X q x hD.1 hadm.1.1 ω (Nat.cast_nonneg n) hnN ?_)
      intro s hs
      have hall := tc_good_all X hω
      have hR : barrierStrategy X 0 0 s ω ≤ (k : ℝ) + 1 :=
        tc_R_le X 0 ω hK.le fun v hv => hall v (hv.trans hs)
      have hD0 := tc_D_nonneg hD.1 s ω
      exact (max_eq_left (by linarith)).symm
    · rw [indicator_of_notMem hω]
      exact zero_le
  rw [← iSup_lintegral_measurable_le_eq_lintegral]
  refine iSup₂_le fun g hg => iSup_le fun hgf => ?_
  have hsup : ∀ ω, g ω = ⨆ k : ℕ, (A k).indicator g ω := by
    intro ω
    obtain ⟨k0, hk0⟩ := hAcover ω
    refine le_antisymm ?_ (iSup_le fun k => indicator_le_self _ _ _)
    calc g ω = (A k0).indicator g ω := (indicator_of_mem hk0 _).symm
      _ ≤ ⨆ k : ℕ, (A k).indicator g ω := le_iSup (fun k => (A k).indicator g ω) k0
  calc ∫⁻ ω, g ω ∂P = ∫⁻ ω, ⨆ k : ℕ, (A k).indicator g ω ∂P := by
        congr 1; funext ω; exact hsup ω
    _ = ⨆ k : ℕ, ∫⁻ ω, (A k).indicator g ω ∂P := by
        refine lintegral_iSup (fun k => hg.indicator (hAm k)) ?_
        intro k k' hkk' ω
        exact indicator_le_indicator_of_subset (hAmono hkk') (fun _ => zero_le) ω
    _ ≤ ENNReal.ofReal (w x) := by
        refine iSup_le fun k => le_trans (lintegral_mono fun ω => ?_) (hk k)
        exact indicator_le_indicator (hgf ω)

theorem final_verification
    (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw00 : w 0 = 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w (Ioi 0))
    (hw_grad : ∀ y : ℝ, 0 < y → 1 ≤ deriv w y)
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.generator w y - q * w y ≤ 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) :
    dividendValue X q x D ≤ ENNReal.ofReal (w x) := by
  by_cases hCtop : C = ⊤
  · refine top_cap X hq (fun C' _ => ⟨hw_cont, hw00, hw_neg, hw_smooth, hw_grad,
      fun y hy _ => hw_gen y hy (by simp [hCtop])⟩) hx hD.1
  · have hCr : ENNReal.ofReal C.toReal = C := ENNReal.ofReal_toReal hCtop
    have hCpos : 0 < C.toReal := ENNReal.toReal_pos hC.ne' hCtop
    have hxC : x ≤ C.toReal := by
      rw [← hCr] at hxc
      exact (ENNReal.ofReal_le_ofReal_iff hCpos.le).1 hxc
    refine finite_cap X hq hCpos ⟨hw_cont, hw00, hw_neg, hw_smooth, hw_grad,
      fun y hy hyC => hw_gen y hy ?_⟩ hx hxC (by rw [hCr]; exact hD)
    rw [← hCr]
    exact (ENNReal.ofReal_lt_ofReal_iff hCpos).2 hyC

end AD3
end


open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw00 : w 0 = 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w (Ioi 0))
    (hw_grad : ∀ y : ℝ, 0 < y → 1 ≤ deriv w y)
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.generator w y - q * w y ≤ 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) :
    dividendValue X q x D ≤ ENNReal.ofReal (w x) :=
  AD3.final_verification X q hq w C hC hw_cont hw00 hw_neg hw_smooth hw_grad hw_gen x hx hxc D hD
