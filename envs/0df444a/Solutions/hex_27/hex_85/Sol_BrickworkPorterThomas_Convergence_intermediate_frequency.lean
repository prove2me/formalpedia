-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.intermediate_frequency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:06:35.70061+00:00
-- url     : https://prove2.me/submissions/1db624c1-32a4-45ae-a19f-8f2fc0c20a40

import Theorems.hex_c3.hex_ab.Thm_BrickworkPorterThomas_Convergence_char_diff_bound
import Definitions.hex_a3.hex_d2.Def_BrickworkPorterThomas_Convergence_Densities
open MeasureTheory BrickworkPorterThomas.Convergence
namespace BPTInterFreq
lemma law_integral (f : ℝ → ℝ) (hf : IsDensity f) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : ℝ → E) :
    ∫ x, h x ∂densityLaw f = ∫ x, f x • h x := by
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul hf.1.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  congr 1; funext x; rw [ENNReal.toReal_ofReal (hf.2.1 x)]
lemma law_prob (f : ℝ → ℝ) (hf : IsDensity f) : IsProbabilityMeasure (densityLaw f) := by
  constructor
  unfold densityLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 (Filter.Eventually.of_forall hf.2.1), hf.2.2.2,
    ENNReal.ofReal_one]
lemma law_supp (f : ℝ → ℝ) (hs : SupportedInUnit f) : densityLaw f (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  unfold densityLaw
  rw [withDensity_apply _ measurableSet_Icc.compl]
  refine (setLIntegral_congr_fun measurableSet_Icc.compl (fun x hx => by rw [hs x hx])).trans ?_
  simp
lemma law_moment (f : ℝ → ℝ) (hf : IsDensity f) (j : ℕ) :
    ∫ x, x ^ j ∂densityLaw f = moment f j := by
  rw [law_integral f hf]; unfold moment; congr 1; funext x; rw [smul_eq_mul, mul_comm]
lemma law_char (f : ℝ → ℝ) (hf : IsDensity f) (t : ℝ) :
    charFun (densityLaw f) t = charDensity f t := by
  rw [charFun_apply_real, law_integral f hf]; unfold charDensity
  congr 1; funext x; rw [Complex.real_smul, mul_comm]; push_cast; ring_nf
end BPTInterFreq
open BPTInterFreq in
theorem solution : ∃ γ c : ℝ, 0 < γ ∧ 0 < c ∧
    ∀ (f g : ℝ → ℝ) (k : ℕ) (d ε h : ℝ),
      IsDensity f → IsDensity g → SupportedInUnit f → SupportedInUnit g →
      ContDiffOn ℝ 1 f (Set.Ioo 0 1) → ContinuousOn f (Set.Icc 0 1) →
      ContDiffOn ℝ 1 g (Set.Ioo 0 1) → ContinuousOn g (Set.Icc 0 1) → 1 ≤ k →
      (∀ j ≤ k, |moment f j - moment g j| ≤ ε) →
      (∀ j, 1 ≤ j → j ≤ k → moment f j ≤ (j.factorial : ℝ) / d ^ j) →
      0 < ε → ε ≤ (d ^ k)⁻¹ → 2 ≤ d →
      Real.sqrt (γ / k) ≤ h → h ≤ 1 →
      ∫⁻ t in {t : ℝ | d / 2 ≤ |t| ∧ |t| ≤ d / h},
          ‖charDensity f t - charDensity g t‖ₑ ^ 2 ≤
        ENNReal.ofReal (d * Real.exp (-(c * k * h ^ 2)) / h) := by
  obtain ⟨c, hc, hcd⟩ := char_diff_bound
  set c1 : ℝ := min c 1 with hc1
  have hc10 : 0 < c1 := lt_min hc one_pos
  refine ⟨14 / c1 + 2, c1 / 2, by positivity, by positivity, ?_⟩
  intro f g k d ε h hf hg hsf hsg _ _ _ _ hk hmom hmf hε hεd hd hγh hh1
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h14 : 0 < 14 / c1 := div_pos (by norm_num) hc10
  have hgk : 0 < (14 / c1 + 2) / k := div_pos (by linarith) hk0
  have hh2 : 14 / c1 + 2 ≤ k * h ^ 2 := by
    have h1 : (14 / c1 + 2) / k ≤ h ^ 2 := by
      calc (14 / c1 + 2) / k = Real.sqrt ((14 / c1 + 2) / k) ^ 2 :=
            (Real.sq_sqrt hgk.le).symm
        _ ≤ h ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hγh 2
    rwa [div_le_iff₀ hk0, mul_comm] at h1
  have hh0 : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr hgk) hγh
  have hhsq : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh1
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    rw [hk1] at hh2; push_cast at hh2
    linarith
  haveI := law_prob f hf
  haveI := law_prob g hg
  have hd0 : 0 < d := by linarith
  have hpt : ∀ t : ℝ, |t| ≤ d / h →
      ‖charDensity f t - charDensity g t‖ ^ 2 ≤ 232 * Real.exp (-(c1 * k * h ^ 2)) := by
    intro t ht
    have hb := hcd (densityLaw g) (densityLaw f) k d inferInstance inferInstance
      (law_supp g hsg) (law_supp f hsf) hk2 hd
      (fun j hj => by
        rw [law_moment g hg, law_moment f hf, abs_sub_comm]; exact (hmom j hj).trans hεd)
      (fun j hj => by
        rw [law_moment f hf]
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · subst h0; simp [moment, hf.2.2.2]
        · exact hmf j hpos hj) t
    rw [law_char g hg, law_char f hf, norm_sub_rev] at hb
    have ht2 : t ^ 2 ≤ d ^ 2 / h ^ 2 := by
      rw [← div_pow, ← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hfrac : h ^ 2 / 2 ≤ d ^ 2 / (d ^ 2 + t ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : h ^ 2 * t ^ 2 ≤ d ^ 2 := by
        rw [le_div_iff₀ (by positivity)] at ht2; linarith
      nlinarith [sq_nonneg h, pow_le_one₀ hh0.le hh1 (n := 2)]
    have he1 : Real.exp (-(c * k * d ^ 2 / (d ^ 2 + t ^ 2))) ≤ Real.exp (-(c1 * k * h ^ 2) / 2) := by
      apply Real.exp_le_exp.mpr
      have hcc : c1 ≤ c := min_le_left _ _
      have : c1 * k * (h ^ 2 / 2) ≤ c * k * (d ^ 2 / (d ^ 2 + t ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcc hk0.le) hfrac (by positivity) (by positivity)
      rw [mul_div_assoc]; linarith
    have he2 : 4 * (2 : ℝ) ^ (-(k : ℝ)) ≤ 4 * Real.exp (-(c1 * k * h ^ 2) / 2) := by
      have hc11 : c1 ≤ 1 := min_le_right _ _
      have h2k : (2 : ℝ) ^ (-(k : ℝ)) = Real.exp (-(k * Real.log 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
      rw [h2k]
      gcongr
      have hl2 : 1 / 2 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have : c1 * h ^ 2 ≤ 1 := by
        have := pow_le_one₀ hh0.le hh1 (n := 2); nlinarith
      nlinarith
    have hE : Real.exp (-(c1 * k * h ^ 2) / 2) ^ 2 = Real.exp (-(c1 * k * h ^ 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hn : ‖charDensity f t - charDensity g t‖ ≤ 14 * Real.exp (-(c1 * k * h ^ 2) / 2) := by
      linarith
    calc ‖charDensity f t - charDensity g t‖ ^ 2 ≤ (14 * Real.exp (-(c1 * k * h ^ 2) / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = 196 * Real.exp (-(c1 * k * h ^ 2)) := by rw [mul_pow, hE]; norm_num
      _ ≤ _ := by nlinarith [Real.exp_pos (-(c1 * k * h ^ 2))]
  have habs : 2 * (232 * Real.exp (-(c1 * k * h ^ 2))) ≤ Real.exp (-(c1 / 2 * k * h ^ 2)) := by
    have h7 : (464 : ℝ) ≤ Real.exp 7 := by
      have he := Real.exp_one_gt_d9
      have : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (464 : ℝ) ≤ 2.7182818283 ^ 7 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) he.le 7
    have hkh : 7 ≤ c1 / 2 * k * h ^ 2 := by
      have : c1 * (14 / c1 + 2) ≤ c1 * (k * h ^ 2) := mul_le_mul_of_nonneg_left hh2 hc10.le
      rw [mul_add, mul_div_cancel₀ _ hc10.ne'] at this
      nlinarith
    have : Real.exp 7 * Real.exp (-(c1 * k * h ^ 2)) ≤ Real.exp (-(c1 / 2 * k * h ^ 2)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    nlinarith [Real.exp_pos (-(c1 * k * h ^ 2))]
  set S : Set ℝ := {t : ℝ | d / 2 ≤ |t| ∧ |t| ≤ d / h} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hSsub : S ⊆ Set.Icc (-(d / h)) (d / h) := fun t ht => abs_le.mp ht.2
  set K : ℝ := 232 * Real.exp (-(c1 * k * h ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  calc ∫⁻ t in S, ‖charDensity f t - charDensity g t‖ₑ ^ 2
      ≤ ∫⁻ t in S, ENNReal.ofReal K := by
        refine setLIntegral_mono' hSm fun t ht => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hpt t ht.2)
    _ = ENNReal.ofReal K * volume S := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal K * volume (Set.Icc (-(d / h)) (d / h)) := by gcongr
    _ = ENNReal.ofReal (K * (2 * d / h)) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul hK0]; congr 2; ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show K * (2 * d / h) = 2 * K * d / h by ring]
        apply div_le_div_of_nonneg_right _ hh0.le
        rw [mul_comm d]
        exact mul_le_mul_of_nonneg_right habs hd0.le
