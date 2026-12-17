-- Prove2me | solution 1 for MultiunitProphetEVT.frechet_dp_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:00:39.920369+00:00
-- url     : https://prove2.me/submissions/e41fc2fd-fe99-4979-9256-eb80c74e14d3

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_4a.hex_d5.Thm_MultiunitProphetEVT_frechet_tail_integral
import Theorems.hex_d6.hex_30.Thm_MultiunitProphetEVT_frechet_tail_regVar
import Theorems.hex_bf.hex_18.Thm_MultiunitProphetEVT_frechet_quantile_regVar

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

section Rfacts
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

private lemma tailF_anti {x y : ℝ} (hxy : x ≤ y) : tailF μ y ≤ tailF μ x := by
  unfold tailF; linarith [(cdf μ).mono hxy]

private lemma tailF_nonneg (x : ℝ) : 0 ≤ tailF μ x := by
  unfold tailF; linarith [cdf_le_one μ x]

private lemma tailF_le_one (x : ℝ) : tailF μ x ≤ 1 := by
  unfold tailF; linarith [cdf_nonneg μ x]

private lemma tailF_meas : Measurable (tailF μ) := by
  have : Measurable (fun x => cdf μ x) := (cdf μ).mono.measurable
  unfold tailF; exact measurable_const.sub this

/-- `R x - R y = ∫_{(x,y]} F̄` and the two-sided bound. -/
private lemma R_diff (hint : ∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) {x y : ℝ} (hxy : x ≤ y) :
    tailF μ y * (y - x) ≤ (∫ u in Ioi x, tailF μ u) - ∫ u in Ioi y, tailF μ u ∧
      (∫ u in Ioi x, tailF μ u) - (∫ u in Ioi y, tailF μ u) ≤ tailF μ x * (y - x) := by
  have hsplit : (∫ u in Ioi x, tailF μ u) =
      (∫ u in Ioc x y, tailF μ u) + ∫ u in Ioi y, tailF μ u := by
    rw [← Ioc_union_Ioi_eq_Ioi hxy]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hint x).mono_set Ioc_subset_Ioi_self) (hint y)
  have hintIoc : IntegrableOn (tailF μ) (Ioc x y) := (hint x).mono_set Ioc_subset_Ioi_self
  have hvol : volume.real (Ioc x y) = y - x := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  rw [hsplit, add_sub_cancel_right]
  constructor
  · have := setIntegral_ge_of_const_le (c := tailF μ y) (f := tailF μ) measurableSet_Ioc
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (fun u hu => tailF_anti μ hu.2) hintIoc
    rw [hvol, smul_eq_mul] at this; linarith
  · have h := setIntegral_mono_on hintIoc (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioc (fun u hu => tailF_anti μ hu.1.le (y := u) (x := x))
    rw [setIntegral_const, hvol, smul_eq_mul] at h
    linarith

end Rfacts

/-- An increasing continuous function `h` with `h 0 = 0` and a positive root of `h x = n`. -/
private lemma inverse_seq (h : ℝ → ℝ) (hcont : Continuous h) (h0 : h 0 = 0)
    (hstrict : ∀ x y, 0 ≤ x → x < y → h x < h y) (hunb : ∀ M : ℝ, ∃ x, 0 ≤ x ∧ M ≤ h x) :
    ∃ V : ℕ → ℝ, (∀ n, 0 < V n) ∧ (∀ n : ℕ, 1 ≤ n → h (V n) = n) := by
  have hex : ∀ n : ℕ, 1 ≤ n → ∃ x, 0 < x ∧ h x = n := by
    intro n hn
    obtain ⟨M, hM0, hM⟩ := hunb n
    obtain ⟨x, hx, hxn⟩ := intermediate_value_Icc hM0 hcont.continuousOn
      (show (n : ℝ) ∈ Icc (h 0) (h M) from ⟨by rw [h0]; positivity, hM⟩)
    refine ⟨x, lt_of_le_of_ne hx.1 ?_, hxn⟩
    rintro rfl
    rw [h0] at hxn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨fun n => if hn : 1 ≤ n then (hex n hn).choose else 1, fun n => ?_, fun n hn => ?_⟩
  · simp only
    split_ifs with hn
    · exact (hex n hn).choose_spec.1
    · exact one_pos
  · simp only [dif_pos hn]
    exact (hex n hn).choose_spec.2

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

/-- `n F̄(U(n)) ≤ 1` and `n F̄(v) > 1` for `v < U(n)`. -/
private lemma tail_at_U (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * tailF μ (U μ n) ≤ 1 ∧ ∀ v, v < U μ n → 1 < (n : ℝ) * tailF μ v := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hp1 : 1 - 1 / (n : ℝ) < 1 := by have : 0 < 1 / (n : ℝ) := by positivity
                                       linarith
  have hn0 : (0 : ℝ) < n := by linarith
  constructor
  · have := (quantile_le_iff μ hp0 hp1 (U μ n)).mp le_rfl
    unfold tailF
    have h1 : 1 - cdf μ (U μ n) ≤ 1 / n := by linarith
    calc (n : ℝ) * (1 - cdf μ (U μ n)) ≤ n * (1 / n) := by gcongr
      _ = 1 := by field_simp
  · intro v hv
    have : ¬ (1 - 1 / (n : ℝ) ≤ cdf μ v) := by
      rw [← quantile_le_iff μ hp0 hp1 v]; exact not_le.mpr hv
    push Not at this
    unfold tailF
    have h1 : 1 / (n : ℝ) < 1 - cdf μ v := by linarith
    calc (1 : ℝ) = n * (1 / n) := by field_simp
      _ < n * (1 - cdf μ v) := by gcongr

private lemma s2_alg {n c0 a b Ra Rb Fa Fb : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b)
    (hFa : 0 < Fa) (hFb : 0 < Fb) (hRb : 0 < Rb) (hRa' : c0 * a = (n - 1) * Ra)
    (hRb' : c0 * b = n * Rb) (hlow : Fb * (b - a) ≤ Ra - Rb) (hup : Ra - Rb ≤ Fa * (b - a)) :
    (1 - 1 / n) * b ≤ a ∧
      n * (1 - a / b) ≤ (Rb / (b * Fb)) / ((Rb / (b * Fb)) + (1 - 1 / n)) ∧
      (Rb / (b * Fb)) / ((Rb / (b * Fb)) + (1 - 1 / n) * (Fa / Fb)) ≤ n * (1 - a / b) := by
  have hb : 0 < b := by linarith
  set K := Rb / (b * Fb) with hKdef
  have hKpos : 0 < K := by positivity
  have hK : Rb = K * (b * Fb) := by rw [hKdef]; field_simp
  have hc : c0 = K * Fb * n := by
    have h1 : (c0 - K * Fb * n) * b = 0 := by rw [hK] at hRb'; linear_combination hRb'
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · linarith
  have hid : (n - 1) * (Ra - Rb) = Fb * (K * (b - n * (b - a))) := by
    linear_combination (-1) * hRa' - (n - 1) * hK + a * hc
  have hn1 : 0 ≤ n - 1 := by linarith
  have key1 : (n - 1) * (b - a) ≤ K * (b - n * (b - a)) := by
    have e := mul_le_mul_of_nonneg_left hlow hn1
    rw [hid] at e
    have e2 : Fb * ((n - 1) * (b - a)) ≤ Fb * (K * (b - n * (b - a))) := by linarith
    exact le_of_mul_le_mul_left e2 hFb
  have key2 : K * (b - n * (b - a)) ≤ (n - 1) * (Fa / Fb) * (b - a) := by
    have e := mul_le_mul_of_nonneg_left hup hn1
    rw [hid] at e
    have e3 : (n - 1) * (Fa * (b - a)) = Fb * ((n - 1) * (Fa / Fb) * (b - a)) := by
      field_simp
    rw [e3] at e
    exact le_of_mul_le_mul_left e hFb
  have hnpos : 0 < n := by linarith
  have hw : n * (1 - a / b) = n * (b - a) / b := by field_simp
  have hnn : n * (1 - 1 / n) = n - 1 := by field_simp
  have hge : 0 ≤ b - n * (b - a) := by
    by_contra hcon; push Not at hcon
    have : 0 ≤ (n - 1) * (b - a) := mul_nonneg hn1 (by linarith)
    nlinarith
  have h1n : 0 ≤ 1 - 1 / n := by rw [sub_nonneg, div_le_one hnpos]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (1 - 1 / n) * b = b - b / n := by ring
    rw [this]
    have : b - a ≤ b / n := by rw [le_div_iff₀ hnpos]; linarith
    linarith
  · rw [hw, div_le_div_iff₀ hb (by positivity)]
    have e : n * (b - a) * (K + (1 - 1 / n)) = n * K * (b - a) + (n - 1) * (b - a) := by
      rw [← hnn]; ring
    rw [e]; nlinarith
  · have hρ : 0 < Fa / Fb := div_pos hFa hFb
    rw [hw, div_le_div_iff₀ (by positivity) hb]
    have e : n * (b - a) * (K + (1 - 1 / n) * (Fa / Fb)) =
        n * K * (b - a) + (n - 1) * (Fa / Fb) * (b - a) := by
      rw [← hnn]; ring
    rw [e]; nlinarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ V : ℕ → ℝ, (∀ n : ℕ, 0 < V n) ∧
      Tendsto (fun n : ℕ => V n / U μ n) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - V (n - 1) / V n)) atTop (nhds γ) ∧
      ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * (∫ u in Ioi (V (n - 1) * y), tailF μ u) /
        V n) atTop (nhds (γ / (1 - γ) * y ^ (-((1 - γ) / γ)))) := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  obtain ⟨hint, hRpos, hK, hRrv⟩ := frechet_tail_integral μ γ ⟨hγ0, hγ1⟩ hD
  obtain ⟨hFpos, hFrv⟩ := frechet_tail_regVar μ γ hγ0 hD
  obtain ⟨hUinf, hUrv⟩ := frechet_quantile_regVar μ γ hγ0 hD
  set c0 := γ / (1 - γ) with hc0def
  have h1γ : 0 < 1 - γ := by linarith
  have hc0 : 0 < c0 := div_pos hγ0 h1γ
  set R : ℝ → ℝ := fun x => ∫ u in Ioi x, tailF μ u with hRdef
  have hRanti : ∀ x y, x ≤ y → R y ≤ R x := by
    intro x y hxy
    have := (R_diff μ hint hxy).1
    have : 0 ≤ tailF μ y * (y - x) := mul_nonneg (tailF_nonneg μ y) (by linarith)
    simp only [hRdef]; linarith
  have hRlip : ∀ x y, x ≤ y → R x - R y ≤ y - x := by
    intro x y hxy
    have := (R_diff μ hint hxy).2
    have : tailF μ x * (y - x) ≤ 1 * (y - x) :=
      mul_le_mul_of_nonneg_right (tailF_le_one μ x) (by linarith)
    simp only [hRdef]; linarith
  have hRcont : Continuous R := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hxy
    · have h1 := hRlip x y hxy; have h2 := hRanti x y hxy
      rw [abs_lt] at hy ⊢; constructor <;> linarith
    · have h1 := hRlip y x hxy; have h2 := hRanti y x hxy
      rw [abs_lt] at hy ⊢; constructor <;> linarith
  set h : ℝ → ℝ := fun x => c0 * x / R x with hhdef
  have hcont : Continuous h :=
    (continuous_const.mul continuous_id).div hRcont (fun x => (hRpos x).ne')
  have hstrict : ∀ x y, 0 ≤ x → x < y → h x < h y := by
    intro x y hx hxy
    simp only [hhdef]
    have hRy := hRpos y
    have hRx := hRpos x
    have hRyx := hRanti x y hxy.le
    calc c0 * x / R x ≤ c0 * x / R y :=
          div_le_div_of_nonneg_left (by positivity) hRy hRyx
      _ < c0 * y / R y := by gcongr
  have hmono : ∀ x y, 0 ≤ x → x ≤ y → h x ≤ h y := by
    intro x y hx hxy
    rcases hxy.lt_or_eq with h' | h'
    · exact (hstrict x y hx h').le
    · rw [h']
  have h0 : h 0 = 0 := by simp [hhdef]
  have hunb : ∀ M : ℝ, ∃ x, 0 ≤ x ∧ M ≤ h x := by
    intro M
    refine ⟨max 0 (M * R 0 / c0), le_max_left _ _, ?_⟩
    set x := max 0 (M * R 0 / c0)
    have hR0 := hRpos 0
    have hRx := hRanti 0 x (le_max_left _ _)
    have hRxpos := hRpos x
    simp only [hhdef]
    rw [le_div_iff₀ hRxpos]
    have : M * R 0 / c0 ≤ x := le_max_right _ _
    rw [div_le_iff₀ hc0] at this
    rcases le_or_gt M 0 with hM | hM
    · have : 0 ≤ c0 * x := mul_nonneg hc0.le (le_max_left _ _)
      nlinarith
    · nlinarith
  obtain ⟨V, hVpos, hVeq⟩ := inverse_seq h hcont h0 hstrict hunb
  have hVmono : ∀ m n : ℕ, 1 ≤ m → m < n → V m < V n := by
    intro m n hm hmn
    by_contra hc; push Not at hc
    have := hmono _ _ (hVpos n).le hc
    rw [hVeq n (by omega), hVeq m hm] at this
    have : (m : ℝ) < n := by exact_mod_cast hmn
    linarith
  have hVinf : Tendsto V atTop atTop := by
    rw [tendsto_atTop]; intro M
    obtain ⟨N, hN⟩ := exists_nat_gt (h (max M 0))
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    by_contra hc; push Not at hc
    have := hmono _ _ (hVpos n).le (le_trans hc.le (le_max_left M 0))
    rw [hVeq n (le_trans (le_max_right _ _) hn)] at this
    have : (N : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
    linarith
  have hhK : ∀ x, 0 < x → h x = c0 / ((R x / (x * tailF μ x)) * tailF μ x) := by
    intro x hx; simp only [hhdef]; have := hFpos x; have := hRpos x; field_simp
  have hUn : Tendsto (fun n : ℕ => U μ n) atTop atTop := hUinf.comp tendsto_natCast_atTop_atTop
  have hS1 : Tendsto (fun n : ℕ => V n / U μ n) atTop (nhds 1) := by
    rw [tendsto_order]; constructor
    · intro l hl
      set lam := (max l 0 + 1) / 2 with hlam
      have hlam0 : 0 < lam := by rw [hlam]; have := le_max_right l 0; linarith
      have hlam1 : lam < 1 := by rw [hlam]; have : max l 0 < 1 := max_lt hl one_pos; linarith
      have hllam : l < lam := by rw [hlam]; have := le_max_left l 0; linarith
      set lam' := (lam + 1) / 2 with hlam'
      have hlam'0 : 0 < lam' := by rw [hlam']; linarith
      have hll' : lam < lam' := by rw [hlam']; linarith
      have hl'1 : lam' < 1 := by rw [hlam']; linarith
      set q := lam / lam' with hq
      have hq0 : 0 < q := div_pos hlam0 hlam'0
      have hq1 : q < 1 := (div_lt_one hlam'0).mpr hll'
      have hρ : Tendsto (fun n : ℕ => tailF μ (q * (lam' * U μ n)) / tailF μ (lam' * U μ n))
          atTop (nhds (q ^ (-1 / γ))) := (hFrv q hq0).comp (hUn.const_mul_atTop hlam'0)
      have hKc : Tendsto (fun n : ℕ => R (lam * U μ n) / ((lam * U μ n) * tailF μ (lam * U μ n)))
          atTop (nhds c0) := hK.comp (hUn.const_mul_atTop hlam0)
      have hlim : Tendsto (fun n : ℕ => c0 / ((R (lam * U μ n) / ((lam * U μ n) *
          tailF μ (lam * U μ n))) * (tailF μ (q * (lam' * U μ n)) / tailF μ (lam' * U μ n))))
          atTop (nhds (c0 / (c0 * q ^ (-1 / γ)))) :=
        tendsto_const_nhds.div (hKc.mul hρ) (by positivity)
      have hval : c0 / (c0 * q ^ (-1 / γ)) < 1 := by
        rw [div_lt_one (by positivity)]
        have : 1 < q ^ (-1 / γ) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hq0 hq1
          (by rw [neg_div]; exact neg_neg_of_pos (by positivity))
        nlinarith
      filter_upwards [hlim.eventually (gt_mem_nhds hval), hUn.eventually (eventually_gt_atTop 0),
        eventually_ge_atTop 2] with n hn hUpos hn2
      have hqq : q * (lam' * U μ n) = lam * U μ n := by rw [hq]; field_simp
      rw [hqq] at hn
      obtain ⟨-, hlt⟩ := tail_at_U μ hn2
      have hv := hlt (lam' * U μ n) (by nlinarith)
      have hx : 0 < lam * U μ n := by positivity
      have hF1 := hFpos (lam * U μ n)
      have hF2 := hFpos (lam' * U μ n)
      have hR1 := hRpos (lam * U μ n)
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hn0 : (0 : ℝ) < n := by linarith
      -- h(lam U) < n
      have hh : h (lam * U μ n) < n := by
        rw [hhK _ hx]
        have hKpos : 0 < R (lam * U μ n) / ((lam * U μ n) * tailF μ (lam * U μ n)) := by positivity
        set Kx := R (lam * U μ n) / ((lam * U μ n) * tailF μ (lam * U μ n))
        set ρ := tailF μ (lam * U μ n) / tailF μ (lam' * U μ n)
        have hρpos : 0 < ρ := by positivity
        have hFeq : tailF μ (lam * U μ n) = ρ * tailF μ (lam' * U μ n) := by
          simp only [ρ]; rw [div_mul_cancel₀ _ hF2.ne']
        rw [hFeq]
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_one (by positivity)] at hn
        nlinarith [mul_lt_mul_of_pos_left hv (show 0 < Kx * ρ by positivity)]
      have hVgt : lam * U μ n < V n := by
        by_contra hc; push Not at hc
        have := hmono _ _ (hVpos n).le hc
        rw [hVeq n (by omega)] at this
        linarith
      rw [lt_div_iff₀ hUpos]
      nlinarith
    · intro u hu
      set lam := (1 + u) / 2 with hlam
      have hlam1 : 1 < lam := by rw [hlam]; linarith
      have hlam0 : 0 < lam := by linarith
      have hlu : lam < u := by rw [hlam]; linarith
      have hρ : Tendsto (fun n : ℕ => tailF μ (lam * U μ n) / tailF μ (U μ n))
          atTop (nhds (lam ^ (-1 / γ))) := (hFrv lam hlam0).comp hUn
      have hKc : Tendsto (fun n : ℕ => R (lam * U μ n) / ((lam * U μ n) * tailF μ (lam * U μ n)))
          atTop (nhds c0) := hK.comp (hUn.const_mul_atTop hlam0)
      have hlim : Tendsto (fun n : ℕ => c0 / ((R (lam * U μ n) / ((lam * U μ n) *
          tailF μ (lam * U μ n))) * (tailF μ (lam * U μ n) / tailF μ (U μ n))))
          atTop (nhds (c0 / (c0 * lam ^ (-1 / γ)))) :=
        tendsto_const_nhds.div (hKc.mul hρ) (by positivity)
      have hval : 1 < c0 / (c0 * lam ^ (-1 / γ)) := by
        rw [one_lt_div (by positivity)]
        have : lam ^ (-1 / γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hlam1
          (by rw [neg_div]; exact neg_neg_of_pos (by positivity))
        nlinarith
      filter_upwards [hlim.eventually (lt_mem_nhds hval), hUn.eventually (eventually_gt_atTop 0),
        eventually_ge_atTop 2] with n hn hUpos hn2
      obtain ⟨hle, -⟩ := tail_at_U μ hn2
      have hx : 0 < lam * U μ n := by positivity
      have hF1 := hFpos (lam * U μ n)
      have hF0 := hFpos (U μ n)
      have hR1 := hRpos (lam * U μ n)
      have hh : (n : ℝ) < h (lam * U μ n) := by
        rw [hhK _ hx]
        have hKpos : 0 < R (lam * U μ n) / ((lam * U μ n) * tailF μ (lam * U μ n)) := by positivity
        set Kx := R (lam * U μ n) / ((lam * U μ n) * tailF μ (lam * U μ n))
        set ρ := tailF μ (lam * U μ n) / tailF μ (U μ n)
        have hρpos : 0 < ρ := by positivity
        have hFeq : tailF μ (lam * U μ n) = ρ * tailF μ (U μ n) := by
          simp only [ρ]; rw [div_mul_cancel₀ _ hF0.ne']
        rw [hFeq]
        rw [lt_div_iff₀ (by positivity)]
        rw [one_lt_div (by positivity)] at hn
        nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ Kx * ρ by positivity)]
      have hVlt : V n < lam * U μ n := by
        by_contra hc; push Not at hc
        have := hmono _ _ hx.le hc
        rw [hVeq n (by omega)] at this
        linarith
      rw [div_lt_iff₀ hUpos]
      nlinarith
  have hS2 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - V (n - 1) / V n)) atTop (nhds γ) := by
    obtain ⟨Kf, hKf⟩ : ∃ Kf : ℕ → ℝ, Kf = fun n => R (V n) / (V n * tailF μ (V n)) := ⟨_, rfl⟩
    obtain ⟨ρf, hρf⟩ : ∃ ρf : ℕ → ℝ, ρf = fun n => tailF μ (V (n - 1)) / tailF μ (V n) :=
      ⟨_, rfl⟩
    have hstep : ∀ n : ℕ, 2 ≤ n → (1 - 1 / (n : ℝ)) * V n ≤ V (n - 1) ∧ V (n - 1) ≤ V n ∧
        (n : ℝ) * (1 - V (n - 1) / V n) ≤ Kf n / (Kf n + (1 - 1 / (n : ℝ))) ∧
        Kf n / (Kf n + (1 - 1 / (n : ℝ)) * ρf n) ≤ (n : ℝ) * (1 - V (n - 1) / V n) := by
      intro n hn
      have hn1 : 1 ≤ n - 1 := by omega
      have hab := hVmono (n - 1) n hn1 (by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hA := hVeq (n - 1) hn1
      have hB := hVeq n (by omega)
      simp only [hhdef] at hA hB
      rw [div_eq_iff (hRpos _).ne', hcast] at hA
      rw [div_eq_iff (hRpos _).ne'] at hB
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      obtain ⟨h1, h2, h3⟩ := s2_alg (n := (n : ℝ)) (c0 := c0) (Ra := R (V (n - 1)))
        (Rb := R (V n)) hn2 (hVpos _) hab (hFpos _) (hFpos _) (hRpos _) hA hB
        (R_diff μ hint hab.le).1 (R_diff μ hint hab.le).2
      refine ⟨h1, hab.le, ?_, ?_⟩
      · rw [hKf]; exact h2
      · rw [hKf, hρf]; exact h3
    have hKn : Tendsto Kf atTop (nhds c0) := by rw [hKf]; exact hK.comp hVinf
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
      simpa using this
    have hρ : Tendsto ρf atTop (nhds 1) := by
      rw [tendsto_order]; constructor
      · intro l hl
        filter_upwards [eventually_ge_atTop 2] with n hn
        obtain ⟨-, hab, -, -⟩ := hstep n hn
        rw [hρf]
        have := tailF_anti μ hab
        rw [lt_div_iff₀ (hFpos _)]; nlinarith [hFpos (V n)]
      · intro u hu
        set c := ((1 + u) / 2) ^ (-γ) with hcdef
        have hc0' : 0 < c := by positivity
        have hc1 : c < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        have hcl : c ^ (-1 / γ) = (1 + u) / 2 := by
          rw [hcdef, ← Real.rpow_mul (by positivity)]
          have : -γ * (-1 / γ) = 1 := by field_simp
          rw [this, Real.rpow_one]
        have hlimc : Tendsto (fun n => tailF μ (c * V n) / tailF μ (V n)) atTop
            (nhds (c ^ (-1 / γ))) := (hFrv c hc0').comp hVinf
        filter_upwards [hlimc.eventually (gt_mem_nhds (by rw [hcl]; linarith : c ^ (-1 / γ) < u)),
          hinv.eventually (lt_mem_nhds hc1), eventually_ge_atTop 2] with n hn hcn hn2
        obtain ⟨hle, -, -, -⟩ := hstep n hn2
        rw [hρf]
        have hcv : c * V n ≤ V (n - 1) := by nlinarith [hVpos n]
        have := tailF_anti μ hcv
        calc tailF μ (V (n - 1)) / tailF μ (V n) ≤ tailF μ (c * V n) / tailF μ (V n) :=
              div_le_div_of_nonneg_right this (hFpos _).le
          _ < u := hn
    have hγeq : c0 / (c0 + 1 * 1) = γ := by rw [hc0def]; field_simp; ring
    have hγeq' : c0 / (c0 + 1) = γ := by rw [hc0def]; field_simp; ring
    have hlo : Tendsto (fun n => Kf n / (Kf n + (1 - 1 / (n : ℝ)) * ρf n)) atTop (nhds γ) := by
      rw [← hγeq]; exact hKn.div (hKn.add (hinv.mul hρ)) (by positivity)
    have hhi : Tendsto (fun n => Kf n / (Kf n + (1 - 1 / (n : ℝ)))) atTop (nhds γ) := by
      rw [← hγeq']; exact hKn.div (hKn.add hinv) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn; exact (hstep n hn).2.2.2
    · filter_upwards [eventually_ge_atTop 2] with n hn; exact (hstep n hn).2.2.1
  refine ⟨V, hVpos, hS1, hS2, ?_⟩
  intro y hy
  have hr : Tendsto (fun n : ℕ => V (n - 1) / V n) atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hS2.mul tendsto_one_div_atTop_nhds_zero_nat)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (n : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have hnn : Tendsto (fun n : ℕ => (n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
    have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp h1)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Function.comp, hc]
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have hRy : Tendsto (fun n : ℕ => R (y * V (n - 1)) / R (V (n - 1))) atTop
      (nhds (y ^ (1 - 1 / γ))) := (hRrv y hy).comp (hVinf.comp (tendsto_sub_atTop_nat 1))
  have := ((hRy.mul (tendsto_const_nhds (x := c0))).mul hnn).mul hr
  rw [mul_one, mul_one, mul_comm] at this
  have hexp : (1 : ℝ) - 1 / γ = -((1 - γ) / γ) := by field_simp; ring
  rw [hexp] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hA := hVeq (n - 1) (by omega)
  simp only [hhdef] at hA
  have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hc, div_eq_iff (hRpos _).ne'] at hA
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hV1 := hVpos (n - 1)
  have hV0 := hVpos n
  have hR1 := hRpos (V (n - 1))
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  simp only [hc, hRdef]
  rw [mul_comm (V (n - 1)) y]
  field_simp
  rw [hc0def] at hA
  linear_combination (∫ u in Ioi (y * V (n - 1)), tailF μ u) * hA
