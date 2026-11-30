-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.U_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:06:02.809688+00:00
-- url     : https://prove2.me/submissions/1817aeb3-c740-494b-839b-90a08305845d

import Theorems.hex_b1.hex_2f.Thm_PeskirShiryaev_AmericanPut_stock_cdf
open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut Filter Topology Set
open scoped NNReal ENNReal

namespace UAn

noncomputable def phi (z : ℝ) : ℝ := Real.exp (-z ^ 2 / 2)

lemma phi_eq : phi = fun z => Real.exp (-(1/2 : ℝ) * z ^ 2) := by
  funext z; unfold phi; congr 1; ring

lemma phi_integrable : Integrable phi := by
  rw [phi_eq]; exact integrable_exp_neg_mul_sq (by norm_num)

lemma phi_cont : Continuous phi := by unfold phi; fun_prop

lemma normalCDF_eq (a : ℝ) : normalCDF a =
    (Real.sqrt (2 * Real.pi))⁻¹ * ((∫ z in Iic 0, phi z) + ∫ z in (0:ℝ)..a, phi z) := by
  unfold normalCDF
  congr 1
  rw [← intervalIntegral.integral_Iic_sub_Iic phi_integrable.integrableOn phi_integrable.integrableOn]
  unfold phi; ring

lemma normalCDF_hasDerivAt (a : ℝ) :
    HasDerivAt normalCDF ((Real.sqrt (2 * Real.pi))⁻¹ * phi a) a := by
  have h : HasDerivAt (fun a => ∫ z in (0:ℝ)..a, phi z) (phi a) a :=
    intervalIntegral.integral_hasDerivAt_right (phi_cont.intervalIntegrable _ _)
      (phi_cont.stronglyMeasurableAtFilter _ _) phi_cont.continuousAt
  have h2 := (h.const_add (∫ z in Iic 0, phi z)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have he : normalCDF = fun a => (Real.sqrt (2 * Real.pi))⁻¹ * ((∫ z in Iic 0, phi z) + ∫ z in (0:ℝ)..a, phi z) := by
    funext a; exact normalCDF_eq a
  rw [he]; exact h2

lemma normalCDF_cont : Continuous normalCDF :=
  continuous_iff_continuousAt.2 fun a => (normalCDF_hasDerivAt a).continuousAt

lemma normalCDF_atBot : Tendsto normalCDF atBot (𝓝 0) := by
  have h := tendsto_integral_Iic_zero (f := phi) (μ := volume) (a := id) tendsto_id
  have h2 := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at h2
  refine h2.congr (fun a => ?_)
  unfold normalCDF phi; rfl


noncomputable def c0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

lemma c0_pos : 0 < c0 := by unfold c0; positivity

noncomputable def arg (γ s x u y : ℝ) : ℝ := (Real.log (y / x) - γ * u) / (s * Real.sqrt u)

noncomputable def kk (γ s x u y : ℝ) : ℝ := if 0 < y then normalCDF (arg γ s x u y) else 0

noncomputable def kkd (γ s x u y : ℝ) : ℝ :=
  if 0 < y then c0 * phi (arg γ s x u y) * (-x⁻¹ / (s * Real.sqrt u)) else 0

lemma tcdf_eq {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) {u x : ℝ} (y : ℝ) (hu : 0 < u) (hx : 0 < x) :
    M.transitionCDF u x y = kk (M.r - M.sigma ^ 2 / 2) M.sigma x u y := by
  unfold Model.transitionCDF kk arg
  simp [not_le.2 hu, hx.ne', hx]

lemma arg_cont (γ s u : ℝ) {x0 y0 : ℝ} (hx : 0 < x0) (hy : 0 < y0) :
    ContinuousAt (fun p : ℝ × ℝ => arg γ s p.1 u p.2) (x0, y0) := by
  unfold arg
  exact (((continuousAt_snd.div continuousAt_fst hx.ne').log (div_pos hy hx).ne').sub
    continuousAt_const).div_const _

lemma kk_cont (γ : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) {x0 : ℝ} (hx : 0 < x0) (y0 : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => kk γ s p.1 u p.2) (x0, y0) := by
  rcases lt_trichotomy y0 0 with hy | hy | hy
  · have hev : (fun p : ℝ × ℝ => kk γ s p.1 u p.2) =ᶠ[𝓝 (x0, y0)] fun _ => 0 := by
      have : ∀ᶠ p : ℝ × ℝ in 𝓝 (x0, y0), p.2 < 0 :=
        continuousAt_snd.eventually (gt_mem_nhds hy)
      filter_upwards [this] with p hp
      simp [kk, not_lt.2 hp.le]
    exact continuousAt_const.congr hev.symm
  · subst hy
    have hS : Tendsto (fun p : ℝ × ℝ => kk γ s p.1 u p.2) (𝓝[{p | 0 < p.2}] (x0, 0)) (𝓝 0) := by
      have h2 : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[{p | 0 < p.2}] (x0, 0)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun p hp => hp⟩
        exact (continuous_snd.tendsto (x0, (0:ℝ))).mono_left nhdsWithin_le_nhds
      have hlog : Tendsto (fun p : ℝ × ℝ => Real.log p.2) (𝓝[{p | 0 < p.2}] (x0, 0)) atBot :=
        Real.tendsto_log_nhdsGT_zero.comp h2
      have hx' : Tendsto (fun p : ℝ × ℝ => -Real.log p.1 - γ * u) (𝓝[{p | 0 < p.2}] (x0, 0))
          (𝓝 (-Real.log x0 - γ * u)) := by
        have : ContinuousAt (fun p : ℝ × ℝ => -Real.log p.1 - γ * u) (x0, 0) :=
          ((continuousAt_fst.log hx.ne').neg).sub continuousAt_const
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      have hsum := (hlog.atBot_add hx').atBot_div_const (mul_pos hs (Real.sqrt_pos.2 hu))
      have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[{p | 0 < p.2}] (x0, 0), 0 < p.1 := by
        apply eventually_nhdsWithin_of_eventually_nhds
        exact continuousAt_fst.eventually (lt_mem_nhds hx)
      have hN := normalCDF_atBot.comp hsum
      refine hN.congr' ?_
      filter_upwards [hev, self_mem_nhdsWithin] with p hp1 hp2
      simp only [Function.comp, kk, if_pos (show 0 < p.2 from hp2), arg]
      rw [Real.log_div hp2.ne' hp1.ne']
      congr 2; ring
    have hC : Tendsto (fun p : ℝ × ℝ => kk γ s p.1 u p.2) (𝓝[{p | 0 < p.2}ᶜ] (x0, 0)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hp
      simp [kk, hp]
    have := hS.sup hC
    rw [← nhdsWithin_union, Set.union_compl_self, nhdsWithin_univ] at this
    show Tendsto _ _ _
    simpa [kk] using this
  · have hev : (fun p : ℝ × ℝ => kk γ s p.1 u p.2) =ᶠ[𝓝 (x0, y0)]
        fun p => normalCDF (arg γ s p.1 u p.2) := by
      have : ∀ᶠ p : ℝ × ℝ in 𝓝 (x0, y0), 0 < p.2 :=
        continuousAt_snd.eventually (lt_mem_nhds hy)
      filter_upwards [this] with p hp
      simp [kk, hp]
    exact (normalCDF_cont.continuousAt.comp (arg_cont γ s u hx hy)).congr hev.symm

lemma phi_le_one (z : ℝ) : phi z ≤ 1 := by
  unfold phi; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg z]

lemma phi_nonneg (z : ℝ) : 0 ≤ phi z := by unfold phi; positivity

lemma kk_hasDerivAt (γ s u y : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => kk γ s x u y) (kkd γ s x u y) x := by
  by_cases hy : 0 < y
  · have hl : HasDerivAt (fun x => Real.log (y / x)) (-x⁻¹) x := by
      have h1 : HasDerivAt (fun x => Real.log y - Real.log x) (-x⁻¹) x := by
        simpa using (Real.hasDerivAt_log hx.ne').const_sub (Real.log y)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with z hz
      exact Real.log_div hy.ne' hz.ne'
    have ha : HasDerivAt (fun x => arg γ s x u y) (-x⁻¹ / (s * Real.sqrt u)) x := by
      unfold arg
      exact (hl.sub_const _).div_const _
    have := (normalCDF_hasDerivAt (arg γ s x u y)).comp x ha
    simp only [kk, kkd, if_pos hy, c0]
    exact this
  · simp only [kk, kkd, if_neg hy]
    exact hasDerivAt_const _ _

lemma kkd_bound (γ : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (y : ℝ) {x : ℝ} (hx : 0 < x) :
    |kkd γ s x u y| ≤ c0 * (x⁻¹ / (s * Real.sqrt u)) := by
  have hq : 0 < s * Real.sqrt u := mul_pos hs (Real.sqrt_pos.2 hu)
  unfold kkd
  split_ifs
  · rw [abs_mul, abs_mul, abs_of_pos c0_pos, abs_of_nonneg (phi_nonneg _), neg_div, abs_neg,
      abs_of_pos (div_pos (inv_pos.2 hx) hq)]
    have := phi_le_one (arg γ s x u y)
    have h0 : 0 < x⁻¹ / (s * Real.sqrt u) := div_pos (inv_pos.2 hx) hq
    exact mul_le_mul_of_nonneg_right (by nlinarith [c0_pos] : c0 * phi _ ≤ c0) h0.le
  · simp only [abs_zero]; exact mul_nonneg c0_pos.le (div_pos (inv_pos.2 hx) hq).le


lemma kk_prob {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) {u x : ℝ} (y : ℝ) (hu : 0 < u) (hx : 0 < x) :
    (M.P {ω | M.stock x u.toNNReal ω ≤ y}).toReal = kk (M.r - M.sigma ^ 2 / 2) M.sigma x u y := by
  rw [stock_cdf M u x y hu hx.le, tcdf_eq M y hu hx]

lemma kk_nonneg_le {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) {u x : ℝ} (y : ℝ) (hu : 0 < u)
    (hx : 0 < x) : 0 ≤ kk (M.r - M.sigma ^ 2 / 2) M.sigma x u y ∧
      kk (M.r - M.sigma ^ 2 / 2) M.sigma x u y ≤ 1 := by
  have := M.probability
  rw [← kk_prob M y hu hx]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma kk_meas (γ s x t : ℝ) {c : ℝ → ℝ} (hc : Measurable c) :
    Measurable (fun u => kk γ s x u (c (t + u))) := by
  have hc' : Measurable (fun u => c (t + u)) := hc.comp (measurable_const.add measurable_id)
  unfold kk
  refine Measurable.ite (measurableSet_lt measurable_const hc') ?_ measurable_const
  refine normalCDF_cont.measurable.comp ?_
  unfold arg
  fun_prop

lemma first_contOn {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ ω, M.payoff (M.stock p.2 (M.T - p.1).toNNReal ω) ∂M.P)
      (Set.Icc 0 M.T ×ˢ Set.Ioi 0) := by
  have := M.probability
  refine continuousOn_of_dominated (bound := fun _ => M.K) ?_ ?_ (integrable_const _) ?_
  · intro p _
    have hB := (M.measurable (M.T - p.1).toNNReal).measurable
    refine Measurable.aestronglyMeasurable ?_
    unfold Model.payoff Model.stock
    fun_prop
  · intro p hp
    refine Filter.Eventually.of_forall fun ω => ?_
    have hx : 0 < p.2 := hp.2
    have hy : 0 ≤ M.stock p.2 (M.T - p.1).toNNReal ω := by
      unfold Model.stock; positivity
    unfold Model.payoff
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) M.K_pos.le
  · refine Filter.Eventually.of_forall fun ω => Continuous.continuousOn ?_
    have hB : Continuous (fun p : ℝ × ℝ => M.B (M.T - p.1).toNNReal ω) :=
      (M.continuous ω).comp (continuous_real_toNNReal.comp (continuous_const.sub continuous_fst))
    have hT : Continuous (fun p : ℝ × ℝ => (((M.T - p.1).toNNReal : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_real_toNNReal.comp (continuous_const.sub continuous_fst))
    unfold Model.payoff Model.stock
    fun_prop

lemma second_eq {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ) {t x : ℝ}
    (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) :
    (∫ u in (0 : ℝ)..(M.T - t), Real.exp (-M.r * u) *
      (M.P {ω | M.stock x u.toNNReal ω ≤ c (t + u)}).toReal) =
    ∫ u in Set.Ioc 0 M.T, Set.indicator (Set.Iic (M.T - t))
      (fun u => Real.exp (-M.r * u) * kk (M.r - M.sigma ^ 2 / 2) M.sigma x u (c (t + u))) u := by
  rw [intervalIntegral.integral_of_le (by linarith [ht.2]), setIntegral_indicator measurableSet_Iic]
  have hs : Set.Ioc 0 M.T ∩ Set.Iic (M.T - t) = Set.Ioc 0 (M.T - t) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith [ht.1]⟩, h3⟩
  rw [hs]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [kk_prob M _ hu.1 hx]

lemma second_contOn {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (hcc : Set.Countable {s | ¬ ContinuousAt c s}) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ u in Set.Ioc 0 M.T, Set.indicator (Set.Iic (M.T - p.1))
      (fun u => Real.exp (-M.r * u) * kk (M.r - M.sigma ^ 2 / 2) M.sigma p.2 u (c (p.1 + u))) u)
      (Set.Icc 0 M.T ×ˢ Set.Ioi 0) := by
  intro p0 hp0
  set γ := M.r - M.sigma ^ 2 / 2
  refine continuousWithinAt_of_dominated (bound := fun _ => (1:ℝ)) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun p => ?_
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.indicator ?_ measurableSet_Iic
    exact (by fun_prop : Measurable fun u : ℝ => Real.exp (-M.r * u)).mul (kk_meas γ M.sigma p.2 p.1 hc)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
    have hk := kk_nonneg_le M (c (p.1 + u)) hu.1 (show 0 < p.2 from hp.2)
    have he : Real.exp (-M.r * u) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [M.r_pos, hu.1])
    rw [Real.norm_eq_abs, Set.indicator_apply]
    split_ifs
    · rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hk.1)]
      calc Real.exp (-M.r * u) * _ ≤ 1 * 1 := mul_le_mul he hk.2 hk.1 zero_le_one
        _ = 1 := one_mul 1
    · simp
  · exact (continuous_const.integrableOn_Icc (a := 0) (b := M.T)).mono_set Set.Ioc_subset_Icc_self
  · have hE : Set.Countable ({u | ¬ ContinuousAt c (p0.1 + u)} ∪ {M.T - p0.1}) :=
      (hcc.preimage (add_right_injective p0.1)).union (Set.countable_singleton _)
    have h1 := hE.ae_notMem volume
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioc] with u hu hu'
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_not] at hu
    obtain ⟨hcu, hne⟩ := hu
    refine ContinuousAt.continuousWithinAt ?_
    have hx0 : 0 < p0.2 := hp0.2
    have hk : ContinuousAt (fun p : ℝ × ℝ =>
        Real.exp (-M.r * u) * kk γ M.sigma p.2 u (c (p.1 + u))) p0 := by
      have hpair : ContinuousAt (fun p : ℝ × ℝ => (p.2, c (p.1 + u))) p0 :=
        continuousAt_snd.prodMk (ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1 + u) hcu
          (by fun_prop))
      have := ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.2, c (p.1 + u)))
        (g := fun q : ℝ × ℝ => kk γ M.sigma q.1 u q.2) (kk_cont γ M.sigma_pos hu'.1 hx0 (c (p0.1 + u))) hpair
      exact continuousAt_const.mul this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine hk.congr ?_
      have : ∀ᶠ p : ℝ × ℝ in 𝓝 p0, u < M.T - p.1 :=
        (continuousAt_const.sub continuousAt_fst).eventually (lt_mem_nhds hlt)
      filter_upwards [this] with p hp
      rw [Set.indicator_of_mem (show u ∈ Set.Iic (M.T - p.1) from le_of_lt hp)]
    · refine continuousAt_const.congr (f := fun _ => (0:ℝ)) ?_
      have : ∀ᶠ p : ℝ × ℝ in 𝓝 p0, M.T - p.1 < u :=
        (continuousAt_const.sub continuousAt_fst).eventually (gt_mem_nhds hgt)
      filter_upwards [this] with p hp
      rw [Set.indicator_of_notMem (show u ∉ Set.Iic (M.T - p.1) from not_le.2 hp)]

end UAn

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (hcc : Set.Countable {s | ¬ ContinuousAt c s}) :
    ContinuousOn (fun p : ℝ × ℝ => M.U c p.1 p.2) (Set.Icc 0 M.T ×ˢ Set.Ioi 0) := by
  have hA := UAn.first_contOn M
  have hB : ContinuousOn (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..(M.T - p.1), Real.exp (-M.r * u) *
      (M.P {ω | M.stock p.2 u.toNNReal ω ≤ c (p.1 + u)}).toReal) (Set.Icc 0 M.T ×ˢ Set.Ioi 0) :=
    (UAn.second_contOn M c hc hcc).congr fun p hp => UAn.second_eq M c hp.1 hp.2
  have hE : Continuous (fun p : ℝ × ℝ => Real.exp (-M.r * (M.T - p.1))) := by fun_prop
  unfold Model.U
  exact (hE.continuousOn.mul hA).add (continuousOn_const.mul hB)
