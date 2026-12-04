-- Prove2me | solution 1 for OCEClocks.DisplayAds.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:38:30.543219+00:00
-- url     : https://prove2.me/submissions/293414e8-977f-49f8-a183-7cdf6692b319

import Mathlib
import Definitions.hex_ba.hex_62.Def_OCEClocks_DisplayAds_PoissonProcess

open MeasureTheory ProbabilityTheory Set

namespace OCEClocks.DisplayAds.Lemma7Aux

lemma arrival_one (G : ℤ → ℝ) : arrival G 1 = G 1 := by
  rw [arrival, if_pos one_pos, show Finset.Ioc (0 : ℤ) 1 = {1} by decide, Finset.sum_singleton]

lemma arrival_zero (G : ℤ → ℝ) : arrival G 0 = -G 0 := by
  simp [arrival]

lemma arrival_ge (G : ℤ → ℝ) (hG : ∀ k, 0 < G k) {k : ℤ} (hk : 0 < k) :
    G 1 ≤ arrival G k := by
  rw [arrival, if_pos hk]
  exact Finset.single_le_sum (f := G) (fun i _ => (hG i).le)
    (Finset.mem_Ioc.2 ⟨one_pos, by omega⟩)

lemma arrival_le (G : ℤ → ℝ) (hG : ∀ k, 0 < G k) {k : ℤ} (hk : ¬ 0 < k) :
    arrival G k ≤ -G 0 := by
  rw [arrival, if_neg hk, neg_le_neg_iff]
  exact Finset.single_le_sum (f := G) (fun i _ => (hG i).le)
    (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)

lemma firstAge_le_iff (G : ℤ → ℝ) (hG : ∀ k, 0 < G k) (x a : ℝ) (ha : 0 ≤ a) :
    firstAge G (Ico 0 x) ≤ a ↔ (x ≤ G 1 ∨ G 0 + G 1 ≤ a) := by
  classical
  by_cases hx : x ≤ G 1
  · have hno : ¬ ∃ k, arrival G k ∈ Ico 0 x := by
      rintro ⟨k, hk0, hkx⟩
      by_cases hk : 0 < k
      · linarith [arrival_ge G hG hk]
      · linarith [arrival_le G hG hk, hG 0]
    simp only [firstAge, if_neg hno]
    simp [ha, hx]
  · push Not at hx
    have hex : ∃ k, arrival G k ∈ Ico 0 x := ⟨1, by rw [arrival_one]; exact ⟨(hG 1).le, hx⟩⟩
    have hinf : sInf {s | ∃ k, arrival G k = s ∧ s ∈ Ico 0 x} = G 1 := by
      apply IsLeast.csInf_eq
      refine ⟨⟨1, arrival_one G, (hG 1).le, hx⟩, ?_⟩
      rintro s ⟨k, rfl, hk0, -⟩
      by_cases hk : 0 < k
      · exact arrival_ge G hG hk
      · linarith [arrival_le G hG hk, hG 0]
    have hsup : sSup {s | ∃ k, arrival G k = s ∧ s < G 1} = -G 0 := by
      apply IsGreatest.csSup_eq
      refine ⟨⟨0, arrival_zero G, by linarith [hG 0, hG 1]⟩, ?_⟩
      rintro s ⟨k, rfl, hk⟩
      by_cases hk' : 0 < k
      · linarith [arrival_ge G hG hk']
      · exact arrival_le G hG hk'
    simp only [firstAge, if_pos hex, hinf, hsup]
    constructor
    · intro h; right; linarith
    · rintro (h | h)
      · linarith
      · linarith

lemma expMeasure_Iic_zero {lam : ℝ} (hlam : 0 < lam) : expMeasure lam (Iic 0) = 0 := by
  have := isProbabilityMeasure_expMeasure hlam
  rw [← ofReal_cdf, cdf_expMeasure_eq hlam]
  simp

lemma ae_pos (lam : ℝ) (hlam : 0 < lam) : ∀ᵐ G ∂gapLaw lam, ∀ k, 0 < G k := by
  have := isProbabilityMeasure_expMeasure hlam
  rw [ae_all_iff]
  intro k
  have hmap : (gapLaw lam).map (fun G => G k) = expMeasure lam :=
    Measure.infinitePi_map_eval _ k
  have h1 : ∀ᵐ g ∂expMeasure lam, 0 < g := by
    rw [ae_iff]
    simp only [not_lt]
    exact expMeasure_Iic_zero hlam
  rw [← hmap] at h1
  exact ae_of_ae_map (measurable_pi_apply k).aemeasurable h1

lemma map_pair (lam : ℝ) (hlam : 0 < lam) :
    (gapLaw lam).map (fun G => (G 1, G 0)) = (expMeasure lam).prod (expMeasure lam) := by
  have := isProbabilityMeasure_expMeasure hlam
  classical
  symm
  apply Measure.prod_eq
  intro s t hs ht
  have hmeas : Measurable (fun G : ℤ → ℝ => (G 1, G 0)) := by fun_prop
  rw [Measure.map_apply hmeas (hs.prod ht)]
  have : (fun G : ℤ → ℝ => (G 1, G 0)) ⁻¹' (s ×ˢ t) =
      Set.pi ({1, 0} : Finset ℤ) (fun i => if i = 1 then s else t) := by
    ext G
    simp
  rw [this, gapLaw, Measure.infinitePi_pi]
  · rw [Finset.prod_pair (by decide)]
    simp
  · intro i _
    split_ifs
    · exact hs
    · exact ht

lemma section_measure (lam : ℝ) (hlam : 0 < lam) (x a g : ℝ) :
    expMeasure lam (Prod.mk g ⁻¹' {p : ℝ × ℝ | x ≤ p.1 ∨ p.2 + p.1 ≤ a}) =
      ENNReal.ofReal (if x ≤ g then 1 else
        if 0 ≤ a - g then 1 - Real.exp (-(lam * (a - g))) else 0) := by
  have := isProbabilityMeasure_expMeasure hlam
  by_cases hg : x ≤ g
  · have : Prod.mk g ⁻¹' {p : ℝ × ℝ | x ≤ p.1 ∨ p.2 + p.1 ≤ a} = univ := by
      ext y; simp [hg]
    rw [this, if_pos hg]; simp
  · have : Prod.mk g ⁻¹' {p : ℝ × ℝ | x ≤ p.1 ∨ p.2 + p.1 ≤ a} = Iic (a - g) := by
      ext y; simp only [mem_preimage, mem_ofPred_eq, hg, false_or, mem_Iic]; constructor <;> intro h <;> linarith
    rw [this, if_neg hg, ← ofReal_cdf, cdf_expMeasure_eq hlam]

lemma pointwise (lam : ℝ) (hlam : 0 < lam) (x a : ℝ) (hx : 0 < x) (g : ℝ) :
    exponentialPDF lam g * ENNReal.ofReal (if x ≤ g then 1 else
        if 0 ≤ a - g then 1 - Real.exp (-(lam * (a - g))) else 0) =
      (Ici x).indicator (fun g => ENNReal.ofReal (lam * Real.exp (-(lam * g)))) g +
      (Ico 0 (min x a)).indicator
        (fun g => ENNReal.ofReal (lam * Real.exp (-(lam * g)) - lam * Real.exp (-(lam * a)))) g := by
  rcases lt_or_ge g 0 with hg0 | hg0
  · rw [exponentialPDF_of_neg hg0]
    simp [indicator, show ¬ x ≤ g by linarith, show ¬ 0 ≤ g by linarith]
  rw [exponentialPDF_of_nonneg hg0]
  by_cases hgx : x ≤ g
  · have : g ∉ Ico 0 (min x a) := fun h => by linarith [h.2, min_le_left x a]
    simp [indicator, hgx, this]
  · push Not at hgx
    rw [if_neg (not_le.2 hgx), indicator_of_notMem (fun h : g ∈ Ici x => by
      exact absurd (mem_Ici.1 h) (not_le.2 hgx)), zero_add]
    by_cases hga : g < min x a
    · have hga' : g < a := lt_of_lt_of_le hga (min_le_right _ _)
      rw [indicator_of_mem (show g ∈ Ico 0 (min x a) from ⟨hg0, hga⟩), if_pos (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]
      ring_nf
    · rw [indicator_of_notMem (fun h => hga h.2)]
      have hag : a ≤ g := by
        rcases le_total x a with h | h
        · exact absurd hgx (not_lt.2 (by simpa [min_eq_left h] using not_lt.1 hga))
        · simpa [min_eq_right h] using not_lt.1 hga
      split_ifs with h
      · have : a = g := by linarith
        subst this; simp
      · simp

lemma tail (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    ∫⁻ g in Ici x, ENNReal.ofReal (lam * Real.exp (-(lam * g))) =
      ENNReal.ofReal (Real.exp (-(lam * x))) := by
  have hint : IntegrableOn (fun g => lam * Real.exp (-(lam * g))) (Ioi x) := by
    have h := (exp_neg_integrableOn_Ioi x hlam).const_mul lam
    simp only [neg_mul] at h
    exact h
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_Ici_eq_integral_Ioi]
  · congr 1
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := fun g => -Real.exp (-(lam * g))) (m := 0)]
    · ring
    · exact (by fun_prop : Continuous fun g => -Real.exp (-(lam * g))).continuousWithinAt
    · intro y _
      exact hasDerivAt_neg_exp_mul_exp
    · exact hint
    · have : Filter.Tendsto (fun g => Real.exp (-(lam * g))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hlam))
      simpa using this.neg
  · exact (integrableOn_Ici_iff_integrableOn_Ioi).2 hint
  · exact ae_of_all _ (fun g => by positivity)

lemma middle (lam : ℝ) (hlam : 0 < lam) (m a : ℝ) (hm : 0 ≤ m) (hma : m ≤ a) :
    ∫⁻ g in Ico 0 m, ENNReal.ofReal (lam * Real.exp (-(lam * g)) - lam * Real.exp (-(lam * a))) =
      ENNReal.ofReal (1 - Real.exp (-(lam * m)) - lam * m * Real.exp (-(lam * a))) := by
  have hcont : Continuous fun g => lam * Real.exp (-(lam * g)) - lam * Real.exp (-(lam * a)) := by
    fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm]
  · congr 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun g => -Real.exp (-(lam * g)) - lam * Real.exp (-(lam * a)) * g)]
    · simp; ring
    · intro y _
      have := (hasDerivAt_neg_exp_mul_exp (r := lam) (x := y)).sub
        ((hasDerivAt_id y).const_mul (lam * Real.exp (-(lam * a))))
      simp only [id, mul_one] at this
      exact this
    · exact hcont.intervalIntegrable _ _
  · exact (hcont.integrableOn_Icc (a := 0) (b := m)).mono_set Ico_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun g hg => ?_)
    have : Real.exp (-(lam * a)) ≤ Real.exp (-(lam * g)) :=
      Real.exp_le_exp.2 (by nlinarith [hg.2])
    simp only [Pi.zero_apply]
    nlinarith

lemma prod_T (lam : ℝ) (hlam : 0 < lam) (x a : ℝ) (hx : 0 < x) (ha : 0 ≤ a) :
    ((expMeasure lam).prod (expMeasure lam)) {p : ℝ × ℝ | x ≤ p.1 ∨ p.2 + p.1 ≤ a} =
      ENNReal.ofReal (Real.exp (-(lam * x))) + ENNReal.ofReal
        (1 - Real.exp (-(lam * min x a)) - lam * min x a * Real.exp (-(lam * a))) := by
  have := isProbabilityMeasure_expMeasure hlam
  have hT : MeasurableSet {p : ℝ × ℝ | x ≤ p.1 ∨ p.2 + p.1 ≤ a} :=
    (measurableSet_le measurable_const measurable_fst).union
      (measurableSet_le (measurable_snd.add measurable_fst) measurable_const)
  rw [Measure.prod_apply hT]
  simp_rw [section_measure lam hlam x a]
  have hpdf : Measurable (exponentialPDF lam) := (measurable_exponentialPDFReal lam).ennreal_ofReal
  rw [show expMeasure lam = volume.withDensity (exponentialPDF lam) from rfl,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hpdf
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  simp_rw [pointwise lam hlam x a hx]
  rw [lintegral_add_left ((by fun_prop : Measurable
      fun g => ENNReal.ofReal (lam * Real.exp (-(lam * g)))).indicator measurableSet_Ici),
    lintegral_indicator measurableSet_Ici, lintegral_indicator measurableSet_Ico,
    tail lam hlam x, middle lam hlam _ a (le_min hx.le ha) (min_le_right _ _)]

end OCEClocks.DisplayAds.Lemma7Aux

open OCEClocks.DisplayAds OCEClocks.DisplayAds.Lemma7Aux in
theorem solution (lam : ℝ) (hlam : 0 < lam) (x : ℝ) (hx : 0 < x) (a : ℝ) (ha : 0 ≤ a) :
    (a < x → firstAgeCDF lam x a =
        1 + Real.exp (-(lam * x)) - (1 + lam * a) * Real.exp (-(lam * a))) ∧
    (x ≤ a → firstAgeCDF lam x a = 1 - lam * x * Real.exp (-(lam * a))) := by
  have key : firstAgeCDF lam x a = Real.exp (-(lam * x)) +
      (1 - Real.exp (-(lam * min x a)) - lam * min x a * Real.exp (-(lam * a))) := by
    have hS : (gapLaw lam {G | firstAge G (Ico 0 x) ≤ a}) =
        gapLaw lam ((fun G : ℤ → ℝ => (G 1, G 0)) ⁻¹' {p : ℝ × ℝ | x ≤ p.1 ∨ p.2 + p.1 ≤ a}) := by
      apply measure_congr
      rw [Filter.eventuallyEq_set]
      filter_upwards [ae_pos lam hlam] with G hG
      simp only [mem_ofPred_eq, mem_preimage]
      rw [firstAge_le_iff G hG x a ha, add_comm (G 0)]
    have hT : MeasurableSet {p : ℝ × ℝ | x ≤ p.1 ∨ p.2 + p.1 ≤ a} :=
      (measurableSet_le measurable_const measurable_fst).union
        (measurableSet_le (measurable_snd.add measurable_fst) measurable_const)
    have hmeas : Measurable (fun G : ℤ → ℝ => (G 1, G 0)) := by fun_prop
    have hnn : 0 ≤ 1 - Real.exp (-(lam * min x a)) - lam * min x a * Real.exp (-(lam * a)) := by
      set m := min x a
      have hm : 0 ≤ m := le_min hx.le ha
      have h1 := Real.add_one_le_exp (lam * m)
      have h2 : Real.exp (-(lam * m)) * Real.exp (lam * m) = 1 := by
        rw [← Real.exp_add]; simp
      have h3 : Real.exp (-(lam * a)) ≤ Real.exp (-(lam * m)) :=
        Real.exp_le_exp.2 (by nlinarith [min_le_right x a])
      have h4 : 0 ≤ lam * m := mul_nonneg hlam.le hm
      have h5 := Real.exp_pos (-(lam * m))
      nlinarith [mul_le_mul_of_nonneg_left h3 h4, mul_le_mul_of_nonneg_left h1 h5.le]
    rw [firstAgeCDF, hS, ← Measure.map_apply hmeas hT, map_pair lam hlam, prod_T lam hlam x a hx ha,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hnn]
  refine ⟨fun hax => ?_, fun hxa => ?_⟩
  · rw [key, min_eq_right hax.le]; ring
  · rw [key, min_eq_left hxa]; ring
