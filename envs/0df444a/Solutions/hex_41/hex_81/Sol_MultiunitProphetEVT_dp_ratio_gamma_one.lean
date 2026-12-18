-- Prove2me | solution 1 for MultiunitProphetEVT.dp_ratio_gamma_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:02.021807+00:00
-- url     : https://prove2.me/submissions/5cf5382d-b97d-4ac4-9b89-b410acc712a7

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Theorems.hex_24.hex_df.Thm_MultiunitProphetEVT_lemma_6_2
import Theorems.hex_d6.hex_30.Thm_MultiunitProphetEVT_frechet_tail_regVar
import Theorems.hex_50.hex_d7.Thm_MultiunitProphetEVT_U_tendsto_atTop_of_pos
import Theorems.hex_99.hex_b6.Thm_MultiunitProphetEVT_tail_integrable_of_mean
import Theorems.hex_c6.hex_a5.Thm_MultiunitProphetEVT_gamma_one_U_negligible
import Theorems.hex_96.hex_2e.Thm_MultiunitProphetEVT_gamma_one_prophet

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

private lemma tailF_facts (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ u, 0 ≤ tailF μ u) ∧ (∀ u, tailF μ u ≤ 1) ∧ Antitone (tailF μ) ∧ Measurable (tailF μ) := by
  have h1 : ∀ u, 0 ≤ tailF μ u := fun u => by unfold tailF; linarith [cdf_le_one μ u]
  have h2 : ∀ u, tailF μ u ≤ 1 := fun u => by unfold tailF; linarith [cdf_nonneg μ u]
  have h3 : Antitone (tailF μ) := fun a b hab => by unfold tailF; linarith [(cdf μ).mono hab]
  exact ⟨h1, h2, h3, h3.measurable⟩

private lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (v : ℝ) : ResAllocGaps.quantile μ p ≤ v ↔ p ≤ cdf μ v := by
  set S := {w : ℝ | p ≤ cdf μ w} with hS
  have hbdd : BddBelow S := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0)).exists
    refine ⟨w, fun s hs => ?_⟩
    by_contra h
    push Not at h
    have := (cdf μ).mono h.le
    simp only [hS, mem_ofPred_eq] at hs
    linarith
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists
    exact ⟨w, hw.le⟩
  have hq : ResAllocGaps.quantile μ p = sInf S := rfl
  constructor
  · intro hqv
    have hup : ∀ w, v < w → p ≤ cdf μ w := by
      intro w hw
      obtain ⟨s, hs, hsw⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt (hq ▸ hqv) hw)
      exact le_trans hs ((cdf μ).mono hsw.le)
    have hrc : Tendsto (cdf μ) (nhdsWithin v (Ioi v)) (nhds (cdf μ v)) :=
      ((cdf μ).right_continuous v).mono Ioi_subset_Ici_self
    exact ge_of_tendsto hrc (eventually_nhdsWithin_of_forall fun w hw => hup w hw)
  · intro h
    rw [hq]
    exact csInf_le hbdd h

/-- Below the quantile `U(t)`, the tail exceeds `1/t`. -/
private lemma tail_gt_of_lt_U (μ : Measure ℝ) [IsProbabilityMeasure μ] {t v : ℝ} (ht : 1 < t)
    (hv : v < U μ t) : 1 / t < tailF μ v := by
  have ht0 : 0 < t := by linarith
  have hp0 : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one ht0]; exact ht
  have hp1 : 1 - 1 / t < 1 := by have : 0 < 1 / t := by positivity
                                 linarith
  have h := (quantile_le_iff μ hp0 hp1 v).not.mp (not_le.mpr hv)
  unfold tailF
  push Not at h
  linarith


/-- At the quantile, `F̄(U(t)) ≤ 1/t`. -/
private lemma tail_U_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 1 < t) :
    tailF μ (U μ t) ≤ 1 / t := by
  have ht0 : 0 < t := by linarith
  have hp0 : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one ht0]; exact ht
  have hp1 : 1 - 1 / t < 1 := by have : 0 < 1 / t := by positivity
                                 linarith
  have h := (quantile_le_iff μ hp0 hp1 (U μ t)).mp le_rfl
  unfold tailF
  linarith

/-- `n F̄(U(n)) → 1` in the Fréchet domain. -/
private lemma n_tail_U (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 < γ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * tailF μ (U μ n)) atTop (nhds 1) := by
  obtain ⟨hpos, hrv⟩ := frechet_tail_regVar μ γ hγ hD
  have hU := U_tendsto_atTop_of_pos μ γ hγ hD
  rw [tendsto_order]
  constructor
  · intro l hl
    by_cases hl0 : l ≤ 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      have := hpos (U μ n)
      have : 0 < (n : ℝ) * tailF μ (U μ n) := by positivity
      linarith
    push Not at hl0
    have hc : Tendsto (fun d : ℝ => d ^ (-1 / γ)) (nhds 1) (nhds 1) := by
      have := (Real.continuousAt_rpow_const 1 (-1 / γ) (Or.inl one_ne_zero)).tendsto
      rwa [Real.one_rpow] at this
    have hev : ∀ᶠ d in nhdsWithin (1 : ℝ) (Ioi 1), l < d ^ (-1 / γ) :=
      nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds hl))
    obtain ⟨d, hdl, hd1⟩ := (hev.and self_mem_nhdsWithin).exists
    have hd1' : (1 : ℝ) < d := hd1
    have hd0 : 0 < d := lt_trans one_pos hd1'
    have hx : Tendsto (fun n : ℕ => d⁻¹ * U μ n) atTop atTop :=
      hU.const_mul_atTop (inv_pos.mpr hd0)
    have hr := (hrv d hd0).comp hx
    filter_upwards [hr.eventually (lt_mem_nhds hdl), hU.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 1] with n h1 h2 h3
    simp only [Function.comp_apply] at h1
    rw [show d * (d⁻¹ * U μ n) = U μ n by field_simp] at h1
    have hlt : d⁻¹ * U μ n < U μ n := by
      have : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd1'
      nlinarith
    have hn1 : (1 : ℝ) < n := by exact_mod_cast h3
    have hn0 : (0 : ℝ) < n := by linarith
    have htail := tail_gt_of_lt_U μ hn1 hlt
    have hpd := hpos (d⁻¹ * U μ n)
    rw [lt_div_iff₀ hpd] at h1
    rw [div_lt_iff₀ hn0] at htail
    calc l = l * 1 := (mul_one l).symm
      _ < l * (tailF μ (d⁻¹ * U μ n) * n) := mul_lt_mul_of_pos_left htail hl0
      _ = (l * tailF μ (d⁻¹ * U μ n)) * n := by ring
      _ < tailF μ (U μ n) * n := mul_lt_mul_of_pos_right h1 hn0
      _ = n * tailF μ (U μ n) := mul_comm _ _
  · intro u hu
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have := tail_U_le μ hn'
    have hn0 : (0 : ℝ) < n := by linarith
    calc (n : ℝ) * tailF μ (U μ n) ≤ n * (1 / n) := mul_le_mul_of_nonneg_left this hn0.le
      _ = 1 := by field_simp
      _ < u := hu

/-- Pointwise limit: `n F̄(U(n) t) → t^{-1/γ}` for `t > 0`. -/
private lemma n_tail_scaled (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 < γ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => (n : ℝ) * tailF μ (U μ n * t)) atTop (nhds (t ^ (-1 / γ))) := by
  obtain ⟨hpos, hrv⟩ := frechet_tail_regVar μ γ hγ hD
  have hU := U_tendsto_atTop_of_pos μ γ hγ hD
  have h1 := (hrv t ht).comp hU
  have h2 := h1.mul (n_tail_U μ γ hγ hD)
  rw [mul_one] at h2
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  rw [mul_comm (U μ n) t]
  have := (hpos (U μ n)).ne'
  field_simp


/-- Tail-integral identity `E[(X - c)⁺] = ∫_c^∞ F̄`. -/
private lemma posPart_integral_eq_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (c : ℝ) :
    ∫ x, max (x - c) 0 ∂μ = ∫ u in Ioi c, tailF μ u := by
  have hint : Integrable (fun x : ℝ => max (x - c) 0) μ :=
    (hmean.sub (integrable_const c)).pos_part
  rw [hint.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun x => le_max_right _ _)]
  have hset : ∀ t : ℝ, 0 < t → {a : ℝ | t < max (a - c) 0} = Ioi (t + c) := by
    intro t ht
    ext a
    simp only [mem_ofPred_eq, mem_Ioi]
    constructor
    · intro h
      rcases le_total (a - c) 0 with h' | h'
      · rw [max_eq_right h'] at h; linarith
      · rw [max_eq_left h'] at h; linarith
    · intro h
      rw [max_eq_left (by linarith)]; linarith
  have h1 : ∫ t in Ioi (0 : ℝ), μ.real {a : ℝ | t < max (a - c) 0} =
      ∫ t in Ioi (0 : ℝ), tailF μ (t + c) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [hset t ht, tailF, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic,
      probReal_univ]
  rw [h1]
  have h2 := (measurePreserving_add_right (volume : Measure ℝ) c).setIntegral_preimage_emb
    (measurableEmbedding_addRight c) (fun u => tailF μ u) (Ioi c)
  have h3 : (fun x : ℝ => x + c) ⁻¹' Ioi c = Ioi 0 := by
    ext x; simp
  rw [h3] at h2
  exact h2


private lemma dp_facts (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) :
    ∀ t j : ℕ, 0 ≤ dpVal μ t j ∧ dpVal μ t j ≤ dpVal μ t (j + 1) := by
  have hae : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
    rw [ae_iff]
    have : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hμ
  have hI : ∀ τ : ℝ, ∫ x in Ici τ, x ∂μ ≤ ∫ x, x ∂μ := fun τ => setIntegral_le_integral hmean hae
  have hI0 : ∀ τ : ℝ, 0 ≤ ∫ x in Ici τ, x ∂μ :=
    fun τ => integral_nonneg_of_ae (ae_restrict_of_ae hae)
  intro t
  induction t with
  | zero => intro j; simp [dpVal]
  | succ t ih =>
    have hbdd : ∀ j, BddAbove (range fun τ : Ici (0 : ℝ) => (∫ x in Ici (τ : ℝ), x ∂μ) +
        dpVal μ t j * μ.real (Ici (τ : ℝ)) + dpVal μ t (j + 1) * μ.real (Iio (τ : ℝ))) := by
      intro j
      refine ⟨(∫ x, x ∂μ) + dpVal μ t j + dpVal μ t (j + 1), ?_⟩
      rintro _ ⟨τ, rfl⟩
      have h1 := hI τ
      have h2 : μ.real (Ici (τ : ℝ)) ≤ 1 := measureReal_le_one
      have h3 : μ.real (Iio (τ : ℝ)) ≤ 1 := measureReal_le_one
      have h4 := (ih j).1
      have h5 := (ih (j + 1)).1
      simp only
      nlinarith
    have hpos : ∀ j, 0 ≤ dpVal μ (t + 1) (j + 1) := by
      intro j
      simp only [dpVal]
      refine le_trans ?_ (le_ciSup (hbdd j) ⟨0, Set.mem_Ici.mpr le_rfl⟩)
      have := hI0 0
      have h4 := (ih j).1
      have h5 := (ih (j + 1)).1
      have h6 := measureReal_nonneg (μ := μ) (s := Ici (0 : ℝ))
      have h7 := measureReal_nonneg (μ := μ) (s := Iio (0 : ℝ))
      simp only
      positivity
    intro j
    cases j with
    | zero =>
      refine ⟨by simp [dpVal], ?_⟩
      have := hpos 0
      simpa [dpVal] using this
    | succ j =>
      refine ⟨hpos j, ?_⟩
      simp only [dpVal]
      refine ciSup_mono (hbdd (j + 1)) (fun τ => ?_)
      have h1 := (ih j).2
      have h2 := (ih (j + 1)).2
      have h6 := measureReal_nonneg (μ := μ) (s := Ici (τ : ℝ))
      have h7 := measureReal_nonneg (μ := μ) (s := Iio (τ : ℝ))
      nlinarith

private lemma dp_zero (μ : Measure ℝ) (n : ℕ) : dpVal μ n 0 = 0 := by
  cases n <;> simp [dpVal]


private lemma ae_nonneg_of (μ : Measure ℝ) (hμ : μ (Iio 0) = 0) : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Iio 0 := by ext; simp
  rw [this]; exact hμ

private lemma real_Iio_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) :
    μ.real (Iio τ) = 1 - μ.real (Ici τ) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]

/-- Boundedness of the family maximized in the DP recursion. -/
private lemma dp_bdd (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (t j : ℕ) :
    BddAbove (range fun τ : Ici (0 : ℝ) => (∫ x in Ici (τ : ℝ), x ∂μ) +
        dpVal μ t j * μ.real (Ici (τ : ℝ)) + dpVal μ t (j + 1) * μ.real (Iio (τ : ℝ))) := by
  have hae := ae_nonneg_of μ hμ
  refine ⟨(∫ x, x ∂μ) + dpVal μ t j + dpVal μ t (j + 1), ?_⟩
  rintro _ ⟨τ, rfl⟩
  have h1 : ∫ x in Ici (τ : ℝ), x ∂μ ≤ ∫ x, x ∂μ := setIntegral_le_integral hmean hae
  have h2 : μ.real (Ici (τ : ℝ)) ≤ 1 := measureReal_le_one
  have h3 : μ.real (Iio (τ : ℝ)) ≤ 1 := measureReal_le_one
  have h4 := (dp_facts μ hμ hmean t j).1
  have h5 := (dp_facts μ hμ hmean t (j + 1)).1
  simp only
  nlinarith


/-- `E[(X-τ)⁺] ≤ E[(X-s)⁺] + (s-τ)⁺`. -/
private lemma tail_shift (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (τ s : ℝ) :
    (∫ u in Ioi τ, tailF μ u) ≤ (∫ u in Ioi s, tailF μ u) + max (s - τ) 0 := by
  rw [← posPart_integral_eq_tail μ hmean τ, ← posPart_integral_eq_tail μ hmean s]
  have h1 : Integrable (fun x : ℝ => max (x - s) 0) μ := (hmean.sub (integrable_const s)).pos_part
  have h2 : Integrable (fun x : ℝ => max (x - τ) 0) μ := (hmean.sub (integrable_const τ)).pos_part
  have : ∫ x, max (x - s) 0 + max (s - τ) 0 ∂μ = (∫ x, max (x - s) 0 ∂μ) + max (s - τ) 0 := by
    rw [integral_add h1 (integrable_const _)]; simp
  rw [← this]
  refine integral_mono h2 (h1.add (integrable_const _)) (fun x => ?_)
  simp only
  rcases le_total (x - τ) 0 with h | h
  · rw [max_eq_right h]; positivity
  · rw [max_eq_left h]
    have := le_max_left (x - s) 0
    have := le_max_left (s - τ) 0
    linarith

/-- The Lagrangian (prophet-type) upper bound `V^dp(n,k) ≤ k s + n E[(X-s)⁺]` for `s ≥ 0`. -/
private lemma dp_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ n k : ℕ, dpVal μ n k ≤ k * s + n * ∫ u in Ioi s, tailF μ u := by
  have hae := ae_nonneg_of μ hμ
  have hR : 0 ≤ ∫ u in Ioi s, tailF μ u := setIntegral_nonneg measurableSet_Ioi (fun u _ => by
    unfold tailF; linarith [cdf_le_one μ u])
  have hEX : (∫ x, x ∂μ) ≤ (∫ u in Ioi s, tailF μ u) + s := by
    have h := tail_shift μ hmean 0 s
    rw [← posPart_integral_eq_tail μ hmean 0] at h
    have : (∫ x, max (x - 0) 0 ∂μ) = ∫ x, x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      simp [hx]
    rw [this, sub_zero, max_eq_left hs] at h
    exact h
  intro n
  induction n with
  | zero => intro k; simp [dpVal]; positivity
  | succ n ih =>
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; rw [dp_zero]; positivity
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      haveI : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩⟩
      simp only [dpVal]
      refine ciSup_le (fun τ => ?_)
      have h1 : ∫ x in Ici (τ : ℝ), x ∂μ ≤ ∫ x, x ∂μ := setIntegral_le_integral hmean hae
      have h0 : ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
      push_cast
      have : (0 : ℝ) ≤ j * s := by positivity
      simp only [zero_mul, add_zero]
      nlinarith
    have h := lemma_6_2 μ hμ hmean (n + 1) k (by omega) hk
    simp only [Nat.add_sub_cancel] at h
    rw [h]
    have h1 := ih k
    have h2 := ih (k - 1)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at h2
    have h3 := tail_shift μ hmean (dpVal μ n k - dpVal μ n (k - 1)) s
    push_cast
    rcases le_total (s - (dpVal μ n k - dpVal μ n (k - 1))) 0 with hm | hm
    · rw [max_eq_right hm] at h3; nlinarith
    · rw [max_eq_left hm] at h3; nlinarith


/-- `n p ≤ (1 − (1−p)^n)(1 + n p)` for `p ∈ [0, 1]`. -/
private lemma np_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    n * p ≤ (1 - (1 - p) ^ n) * (1 + n * p) := by
  have h1 : 1 + n * p ≤ (1 + p) ^ n := one_add_mul_le_pow (by linarith) n
  have h2 : (1 - p) ^ n * (1 + p) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
  have h4 : (1 - p) ^ n * (1 + n * p) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h1 h3) h2
  nlinarith


/-- A generic squeeze: `X_n / L_n → 1` from an upper bound `X ≤ K U + L` and a family of lower
bounds `L − (c−1) U ≤ X (1 + N_c)`, `N_c ≤ 3/c`, when `U = o(L)`. -/
private lemma ratio_tendsto_one {X U L : ℕ → ℝ} {K : ℝ} (N : ℝ → ℕ → ℝ)
    (hL : ∀ᶠ n in atTop, 0 < L n) (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hUL : Tendsto (fun n => U n / L n) atTop (nhds 0))
    (hup : ∀ᶠ n in atTop, X n ≤ K * U n + L n)
    (hN : ∀ c : ℝ, 2 ≤ c → ∀ᶠ n in atTop, N c n ≤ 3 / c)
    (hlow : ∀ c : ℝ, 2 ≤ c → ∀ᶠ n in atTop, L n - (c - 1) * U n ≤ X n * (1 + N c n)) :
    Tendsto (fun n => X n / L n) atTop (nhds 1) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 - l := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 + 12 / ε := ⟨_, rfl⟩
    have hc2 : 2 ≤ c := by rw [hc]; have : 0 < 12 / ε := by positivity
                           linarith
    have hc0 : 0 < c := by linarith
    have h3c : 3 / c ≤ ε / 4 := by
      rw [div_le_iff₀ hc0, hc]
      have : ε * (12 / ε) = 12 := by field_simp
      nlinarith
    have hr : Tendsto (fun n => (c - 1) * (U n / L n)) atTop (nhds 0) := by
      simpa using hUL.const_mul (c - 1)
    filter_upwards [hL, hX, hr.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)),
      hN c hc2, hlow c hc2] with n hLn hXn hrn hNn hlown
    rw [lt_div_iff₀ hLn]
    have e : (c - 1) * U n = (c - 1) * (U n / L n) * L n := by field_simp
    have hU' : (c - 1) * U n < ε / 4 * L n := by
      rw [e]; exact mul_lt_mul_of_pos_right hrn hLn
    have hXN : X n * (1 + N c n) ≤ X n * (1 + ε / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hXn
    have key : L n * (1 - ε / 4) < X n * (1 + ε / 4) := by nlinarith
    have hl' : l = 1 - ε := by rw [hε]; ring
    rw [hl']
    have h2 : (1 - ε) * L n * (1 + ε / 4) ≤ L n * (1 - ε / 4) := by nlinarith [mul_pos hLn hε0]
    have h4 : 0 < 1 + ε / 4 := by positivity
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon h4.le
    nlinarith
  · intro u hu
    have h0 : Tendsto (fun n => K * (U n / L n)) atTop (nhds 0) := by
      simpa using hUL.const_mul K
    filter_upwards [hL, hup, h0.eventually (gt_mem_nhds (show (0 : ℝ) < u - 1 by linarith))]
      with n hLn hupn hn
    rw [div_lt_iff₀ hLn]
    have e : K * U n = K * (U n / L n) * L n := by field_simp
    have := mul_lt_mul_of_pos_right hn hLn
    nlinarith


/-- `R(U) − R(cU) ≤ (c−1) U F̄(U)` for `U ≥ 0`, `c ≥ 1`. -/
private lemma R_diff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : ∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) {u c : ℝ} (hu : 0 ≤ u) (hc : 1 ≤ c) :
    (∫ v in Ioi u, tailF μ v) - (c - 1) * u * tailF μ u ≤ ∫ v in Ioi (c * u), tailF μ v := by
  obtain ⟨h0, h1, hanti, hmeas⟩ := tailF_facts μ
  have hle : u ≤ c * u := by nlinarith
  have hsplit : ∫ v in Ioi u, tailF μ v =
      (∫ v in Ioc u (c * u), tailF μ v) + ∫ v in Ioi (c * u), tailF μ v := by
    rw [← Ioc_union_Ioi_eq_Ioi hle]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hint _).mono_set Ioc_subset_Ioi_self) (hint _)
  have hbound : ∫ v in Ioc u (c * u), tailF μ v ≤ (c - 1) * u * tailF μ u := by
    calc ∫ v in Ioc u (c * u), tailF μ v ≤ ∫ v in Ioc u (c * u), tailF μ u :=
          setIntegral_mono_on ((hint _).mono_set Ioc_subset_Ioi_self)
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
            (fun v hv => hanti hv.1.le)
      _ = (c - 1) * u * tailF μ u := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul]
          ring
  linarith


/-- `V(t, j) ≤ V(t, j')` for `j ≤ j'`. -/
private lemma dp_mono_j (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (t : ℕ) {j j' : ℕ} (hjj : j ≤ j') :
    dpVal μ t j ≤ dpVal μ t j' := by
  induction j', hjj using Nat.le_induction with
  | base => exact le_rfl
  | succ j' _ ih => exact le_trans ih (dp_facts μ hμ hmean t j').2

/-- One unit, fixed threshold `u ≥ 0`: `a (1 − (1−q)^m) ≤ q V(m, 1)` with
`a = E[X 1{X ≥ u}]`, `q = P(X ≥ u)`. -/
private lemma dp_single_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) {u : ℝ} (hu : 0 ≤ u) :
    ∀ m : ℕ, (∫ x in Ici u, x ∂μ) * (1 - (1 - μ.real (Ici u)) ^ m) ≤
      μ.real (Ici u) * dpVal μ m 1 := by
  have hae := ae_nonneg_of μ hμ
  have ha0 : 0 ≤ ∫ x in Ici u, x ∂μ := integral_nonneg_of_ae (ae_restrict_of_ae hae)
  intro m
  induction m with
  | zero => simp [dpVal]
  | succ m ih =>
    have hbdd := dp_bdd μ hμ hmean m 0
    have hV : (∫ x in Ici u, x ∂μ) + dpVal μ m 0 * μ.real (Ici u) +
        dpVal μ m (0 + 1) * μ.real (Iio u) ≤ dpVal μ (m + 1) (0 + 1) := by
      simp only [dpVal]
      exact le_ciSup hbdd ⟨u, Set.mem_Ici.mpr hu⟩
    have hP := real_Iio_eq μ u
    have hp0 := measureReal_nonneg (μ := μ) (s := Ici u)
    have hp1 : μ.real (Ici u) ≤ 1 := measureReal_le_one
    rw [dp_zero, zero_mul, add_zero, hP] at hV
    simp only [zero_add] at hV
    have hq : 0 ≤ 1 - μ.real (Ici u) := by linarith
    have e : (∫ x in Ici u, x ∂μ) * (1 - (1 - μ.real (Ici u)) ^ (m + 1)) =
        (∫ x in Ici u, x ∂μ) * μ.real (Ici u) +
          (1 - μ.real (Ici u)) * ((∫ x in Ici u, x ∂μ) * (1 - (1 - μ.real (Ici u)) ^ m)) := by
      ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left ih hq
    have h2 := mul_le_mul_of_nonneg_left hV hp0
    nlinarith

/-- `∫_u^∞ F̄ ≤ E[X 1{X ≥ u}]` for `u ≥ 0`. -/
private lemma R_le_mean_above (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in Ioi u, tailF μ v) ≤ ∫ x in Ici u, x ∂μ := by
  rw [← posPart_integral_eq_tail μ hmean u, ← integral_indicator measurableSet_Ici]
  refine integral_mono (hmean.sub (integrable_const u)).pos_part
    (hmean.indicator measurableSet_Ici) (fun x => ?_)
  simp only [Set.indicator]
  split_ifs with h
  · rcases le_total (x - u) 0 with h' | h'
    · rw [max_eq_right h']; exact le_trans hu h
    · rw [max_eq_left h']; linarith
  · rw [Set.mem_Ici, not_le] at h
    rw [max_eq_right (by linarith)]

/-- The DP value dominates `n R(u)/(1 + n P(X ≥ u))`. -/
private lemma dp_lower_R (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) {u : ℝ} (hu : 0 ≤ u) (hq : 0 < μ.real (Ici u))
    (n k : ℕ) (hk : 1 ≤ k) :
    n * (∫ v in Ioi u, tailF μ v) ≤ dpVal μ n k * (1 + n * μ.real (Ici u)) := by
  have hs := dp_single_mean μ hμ hmean hu n
  set a := ∫ x in Ici u, x ∂μ with ha
  set q := μ.real (Ici u) with hqdef
  have hq1 : q ≤ 1 := measureReal_le_one
  have hae := ae_nonneg_of μ hμ
  have ha0 : 0 ≤ a := integral_nonneg_of_ae (ae_restrict_of_ae hae)
  have hnp := np_le n hq.le hq1
  have hV1 : dpVal μ n 1 ≤ dpVal μ n k := dp_mono_j μ hμ hmean n hk
  have hV0 := (dp_facts μ hμ hmean n 1).1
  have hR := R_le_mean_above μ hmean hu
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- `a n q ≤ q V (1 + n q)`
  have h1 : a * (n * q) ≤ a * ((1 - (1 - q) ^ n) * (1 + n * q)) := mul_le_mul_of_nonneg_left hnp ha0
  have h2 : a * (1 - (1 - q) ^ n) * (1 + n * q) ≤ q * dpVal μ n 1 * (1 + n * q) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  have h3 : q * (a * n) ≤ q * (dpVal μ n 1 * (1 + n * q)) := by nlinarith
  have h4 : a * n ≤ dpVal μ n 1 * (1 + n * q) := le_of_mul_le_mul_left h3 hq
  have h5 : dpVal μ n 1 * (1 + n * q) ≤ dpVal μ n k * (1 + n * q) :=
    mul_le_mul_of_nonneg_right hV1 (by positivity)
  nlinarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 1))
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => dpVal μ n k / prophetVal μ n k) atTop (nhds 1) := by
  obtain ⟨ht0, ht1, hanti, hmeas⟩ := tailF_facts μ
  obtain ⟨hpos, -⟩ := frechet_tail_regVar μ 1 one_pos hD
  have hU := U_tendsto_atTop_of_pos μ 1 one_pos hD
  have hint := tail_integrable_of_mean μ hmean
  have hUL := gamma_one_U_negligible μ hmean hD
  have hPL := gamma_one_prophet μ hμ hmean hD k hk
  have htail : ∀ y : ℝ, μ.real (Ioi y) = tailF μ y := by
    intro y
    rw [tailF, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  have hRpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * ∫ u in Ioi (U μ n), tailF μ u := by
    filter_upwards [hU.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hUn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hR : 0 < ∫ u in Ioi (U μ n), tailF μ u := by
      have h1 : ∫ u in Ioi (U μ n), tailF μ u ≥ ∫ u in Ioc (U μ n) (U μ n + 1), tailF μ u :=
        setIntegral_mono_set (hint _) (Eventually.of_forall fun y => ht0 y)
          (Eventually.of_forall Ioc_subset_Ioi_self)
      have h2 := setIntegral_ge_of_const_le_real (μ := volume)
        (s := Ioc (U μ n) (U μ n + 1)) (c := tailF μ (U μ n + 1))
        (f := tailF μ) measurableSet_Ioc measure_Ioc_lt_top.ne
        (fun u hu => hanti hu.2) ((hint _).mono_set Ioc_subset_Ioi_self)
      rw [Real.volume_real_Ioc_of_le (by linarith)] at h2
      have := hpos (U μ n + 1)
      nlinarith
    positivity
  have hVL : Tendsto (fun n : ℕ => dpVal μ n k / ((n : ℝ) * ∫ u in Ioi (U μ n), tailF μ u))
      atTop (nhds 1) := by
    refine ratio_tendsto_one (K := k) (U := fun n : ℕ => U μ n)
      (fun c n => n * tailF μ (c * U μ n / 2)) hRpos ?_ hUL ?_ ?_ ?_
    · exact Eventually.of_forall fun n => (dp_facts μ hμ hmean n k).1
    · filter_upwards [hU.eventually (eventually_gt_atTop 0)] with n hUn
      exact dp_upper μ hμ hmean hUn.le n k
    · intro c hc
      have h := n_tail_scaled μ 1 one_pos hD (c / 2) (by linarith)
      have hlt : (c / 2) ^ (-1 / (1 : ℝ)) < 3 / c := by
        rw [div_one, Real.rpow_neg_one, inv_div]
        exact div_lt_div_of_pos_right (by norm_num) (by linarith)
      filter_upwards [h.eventually (gt_mem_nhds hlt)] with n hn
      rw [show c * U μ n / 2 = U μ n * (c / 2) by ring]
      exact hn.le
    · intro c hc
      filter_upwards [hU.eventually (eventually_gt_atTop 0), eventually_gt_atTop 1] with n hUn hn1
      have hn1' : (1 : ℝ) < n := by exact_mod_cast hn1
      have hcU : 0 < c * U μ n := by have : (0 : ℝ) < c := by linarith
                                     positivity
      have hq : 0 < μ.real (Ici (c * U μ n)) := by
        have := hpos (c * U μ n)
        rw [← htail] at this
        exact lt_of_lt_of_le this (measureReal_mono Ioi_subset_Ici_self)
      have h1 := dp_lower_R μ hμ hmean hcU.le hq n k hk
      have hqle : μ.real (Ici (c * U μ n)) ≤ tailF μ (c * U μ n / 2) := by
        rw [← htail]
        exact measureReal_mono (fun x hx => by
          simp only [Set.mem_Ici] at hx
          simp only [Set.mem_Ioi]
          linarith)
      have h2 := R_diff μ hint hUn.le (show (1 : ℝ) ≤ c by linarith)
      have h3 : (n : ℝ) * tailF μ (U μ n) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (tail_U_le μ hn1') (show (0 : ℝ) ≤ n by positivity)
        rwa [mul_one_div_cancel (by positivity)] at this
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hV0 := (dp_facts μ hμ hmean n k).1
      have h4 : (n : ℝ) * ((c - 1) * U μ n * tailF μ (U μ n)) ≤ (c - 1) * U μ n := by
        have hc1 : 0 ≤ (c - 1) * U μ n := by
          have : 0 ≤ c - 1 := by linarith
          positivity
        nlinarith
      have h5 : dpVal μ n k * (1 + n * μ.real (Ici (c * U μ n))) ≤
          dpVal μ n k * (1 + n * tailF μ (c * U μ n / 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hV0
      nlinarith [mul_le_mul_of_nonneg_left h2 hn0]
  have := hVL.div hPL one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [hRpos] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _
