-- Prove2me | solution 1 for MultiunitProphetEVT.proposition_6_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:12:12.282774+00:00
-- url     : https://prove2.me/submissions/c73e93a3-092f-4ebd-a583-c3929ebf74bc

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Definitions.hex_ad.hex_20.Def_MultiunitProphetEVT_WSeq
import Theorems.hex_c9.hex_01.Thm_MultiunitProphetEVT_lemma_6_6
import Theorems.hex_0a.hex_c2.Thm_MultiunitProphetEVT_lemma_C_3
import Theorems.hex_be.hex_ca.Thm_MultiunitProphetEVT_rightEndpoint_of_neg
import Theorems.hex_08.hex_b3.Thm_MultiunitProphetEVT_weibull_endpoint_regVar
import Theorems.hex_99.hex_bf.Thm_MultiunitProphetEVT_weibull_tail_integral
import Theorems.hex_f1.hex_bf.Thm_MultiunitProphetEVT_weibull_dp_normalization

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set Asymptotics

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

private lemma quantile_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {p q : ℝ} (hp0 : 0 < p)
    (hq1 : q < 1) (hpq : p ≤ q) : ResAllocGaps.quantile μ p ≤ ResAllocGaps.quantile μ q := by
  rw [quantile_le_iff μ hp0 (lt_of_le_of_lt hpq hq1)]
  exact le_trans hpq ((quantile_le_iff μ (lt_of_lt_of_le hp0 hpq) hq1 _).mp le_rfl)


/-- Tail-integral identity `E[(X - c)⁺] = ∫_c^∞ F̄`. -/
private lemma quantile_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ ResAllocGaps.quantile μ p := by
  by_contra h
  push Not at h
  have := (quantile_le_iff μ hp0 hp1 (ResAllocGaps.quantile μ p)).mp le_rfl
  have hc : cdf μ (ResAllocGaps.quantile μ p) ≤ 0 := by
    rw [cdf_eq_real]
    have : μ (Iic (ResAllocGaps.quantile μ p)) = 0 :=
      measure_mono_null (Iic_subset_Iio.mpr h) hμ
    simp [Measure.real, this]
  linarith

/-- The CE heuristic is a feasible policy: `V^ce ≤ V^dp`. -/


private lemma ae_nonneg_of (μ : Measure ℝ) (hμ : μ (Iio 0) = 0) : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Iio 0 := by ext; simp
  rw [this]; exact hμ

private lemma ceVal_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) :
    ∀ n k : ℕ, 0 ≤ ceVal μ n k := by
  have hae : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
    rw [ae_iff]
    have : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hμ
  intro n
  induction n with
  | zero => intro k; simp [ceVal]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [ceVal]
    | succ j =>
      rw [ceVal]
      split_ifs
      · have h1 := integral_nonneg_of_ae (ae_restrict_of_ae hae
          (s := Ici (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))))
        have h2 := ih j
        have h3 := ih (j + 1)
        have h4 := measureReal_nonneg (μ := μ)
          (s := Ici (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))))
        have h5 := measureReal_nonneg (μ := μ)
          (s := Iio (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))))
        have := mul_nonneg h2 h4
        have := mul_nonneg h3 h5
        linarith
      · have h1 := integral_nonneg_of_ae hae
        have h2 := ih j
        linarith

private lemma ceVal_zero (μ : Measure ℝ) (n : ℕ) : ceVal μ n 0 = 0 := by
  cases n <;> simp [ceVal]

/-- CE lower bound: with `u = F←(1 - k/(m+1))`, `V^ce(m+i, j) ≥ u j i/(m+i)` for `j ≤ k ≤ m`
(each acceptance after time `m` is worth at least `u`; acceptance times form a uniform subset). -/
private lemma ce_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∀ i j : ℕ, j ≤ k → ResAllocGaps.quantile μ (1 - (k : ℝ) / ((m : ℝ) + 1)) * j * i /
      ((m : ℝ) + i) ≤ ceVal μ (m + i) j := by
  set u := ResAllocGaps.quantile μ (1 - (k : ℝ) / ((m : ℝ) + 1)) with hu
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans hk hkm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hp0 : 0 < 1 - (k : ℝ) / ((m : ℝ) + 1) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hp1 : 1 - (k : ℝ) / ((m : ℝ) + 1) < 1 := by
    have : 0 < (k : ℝ) / ((m : ℝ) + 1) := by positivity
    linarith
  have hu0 : 0 ≤ u := quantile_nonneg μ hμ hp0 hp1
  intro i
  induction i with
  | zero =>
    intro j hj
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    exact ceVal_nonneg μ hμ m j
  | succ i ih =>
    intro j hj
    cases j with
    | zero => simp [ceVal_zero]
    | succ j' =>
      have hlt : j' + 1 < m + (i + 1) := by omega
      have h66 := lemma_6_6 μ hμ hcont hmean (m + (i + 1)) (j' + 1) (by omega) (by omega)
        hlt.le
      simp only [if_pos hlt] at h66
      rw [show m + (i + 1) - 1 = m + i by omega, Nat.add_sub_cancel] at h66
      push_cast at h66 ⊢
      set T : ℝ := (m : ℝ) + i with hT
      have hT1 : (1 : ℝ) ≤ T := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
                                   linarith
      have hTe : (m : ℝ) + ((i : ℝ) + 1) = T + 1 := by rw [hT]; ring
      rw [hTe] at h66 ⊢
      set J : ℝ := (j' : ℝ) + 1 with hJ
      have hJk : J ≤ k := by rw [hJ]; exact_mod_cast hj
      have hJT : J ≤ T + 1 := by
        have : (J : ℝ) ≤ m := le_trans hJk hkm'
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith
      set q := ResAllocGaps.quantile μ (1 - J / (T + 1)) with hq
      have hqp0 : 0 < 1 - (k : ℝ) / ((m : ℝ) + 1) := hp0
      have hqp1 : 1 - J / (T + 1) < 1 := by
        have : 0 < J / (T + 1) := by positivity
        linarith
      have huq : u ≤ q := by
        refine quantile_mono μ hp0 hqp1 ?_
        have : J / (T + 1) ≤ (k : ℝ) / ((m : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          nlinarith
        linarith
      have hI : 0 ≤ ∫ u in Ioi q, tailF μ u := setIntegral_nonneg measurableSet_Ioi (fun u _ => by
        unfold tailF; linarith [cdf_le_one μ u])
      have hA := ih j' (by omega)
      have hB := ih (j' + 1) hj
      push_cast at hA hB
      rw [← hJ] at hB
      have hc1 : 0 ≤ J / (T + 1) := by positivity
      have hc2 : 0 ≤ 1 - J / (T + 1) := by rw [sub_nonneg, div_le_one (by positivity)]; exact hJT
      have e1 := mul_le_mul_of_nonneg_left hA hc1
      have e2 := mul_le_mul_of_nonneg_left hB hc2
      have e3 : u * (J / (T + 1)) ≤ q * (J / (T + 1)) := mul_le_mul_of_nonneg_right huq hc1
      have hL : J / (T + 1) * (u * j' * i / T) + u * (J / (T + 1)) +
          (1 - J / (T + 1)) * (u * J * i / T) = u * J * (i + 1) / (T + 1) := by
        rw [hJ, hT]; field_simp; ring
      rw [h66]
      linarith

private lemma U_mono' (μ : Measure ℝ) [IsProbabilityMeasure μ] {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) :
    U μ s ≤ U μ t := by
  unfold U
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  apply quantile_mono μ
  · rw [sub_pos, div_lt_one hs0]; exact hs
  · have : 0 < 1 / t := by positivity
    linarith
  · have : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs0 hst
    linarith

/-- `j · V(m, 1) ≤ V(j m, j)`. -/
private lemma endpoint_unique (μ : Measure ℝ) [IsProbabilityMeasure μ] {x y : ℝ}
    (hx : IsRightEndpoint μ x) (hy : IsRightEndpoint μ y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := hy.2 x h; rw [hx.1] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := hx.2 y h; rw [hy.1] at this; exact absurd this (lt_irrefl _)

/-- Rewards lie below the end-point almost surely. -/
private lemma ae_le_endpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] {xs : ℝ}
    (hxs : IsRightEndpoint μ xs) : ∀ᵐ x ∂μ, x ≤ xs := by
  rw [ae_iff]
  have hset : {a : ℝ | ¬ a ≤ xs} = (Iic xs)ᶜ := by ext; simp
  rw [hset, prob_compl_eq_zero_iff measurableSet_Iic]
  have h1 := hxs.1
  rw [cdf_eq_real] at h1
  have : μ (Iic xs) ≠ ⊤ := measure_ne_top μ _
  rw [Measure.real, ENNReal.toReal_eq_one_iff] at h1
  exact h1

/-- A nonnegative sequence that never increases above `M` and gains at most `1` per step below
`M` is bounded. -/
private lemma bdd_of_cap (x : ℕ → ℝ) (hx0 : ∀ n, 0 ≤ x n) (M : ℝ)
    (hstep : ∀ᶠ n : ℕ in atTop, (M ≤ x (n - 1) → x n ≤ x (n - 1)) ∧ (x (n - 1) < M → x n ≤ M + 1)) :
    ∃ C : ℝ, ∀ n : ℕ, |x n| ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep.and (eventually_ge_atTop 1))
  set B := max (x N) (M + 1)
  have hclaim : ∀ m : ℕ, x (N + m) ≤ B := by
    intro m
    induction m with
    | zero => exact le_max_left _ _
    | succ m ih =>
      obtain ⟨⟨h1, h2⟩, -⟩ := hN (N + (m + 1)) (by omega)
      have hsub : N + (m + 1) - 1 = N + m := by omega
      rw [hsub] at h1 h2
      by_cases h : M ≤ x (N + m)
      · exact le_trans (h1 h) ih
      · push Not at h
        exact le_trans (h2 h) (le_max_right _ _)
  refine ⟨B + ∑ i ∈ Finset.range N, x i, fun n => ?_⟩
  rw [abs_of_nonneg (hx0 n)]
  have hS0 : 0 ≤ ∑ i ∈ Finset.range N, x i := Finset.sum_nonneg (fun i _ => hx0 i)
  have hB0 : 0 ≤ B := le_trans (hx0 N) (le_max_left _ _)
  rcases lt_or_ge n N with h | h
  · have := Finset.single_le_sum (fun i _ => hx0 i) (Finset.mem_range.mpr h)
    linarith
  · have := hclaim (n - N)
    rw [Nat.add_sub_cancel' h] at this
    linarith

/-- For a continuous distribution function and `p ∈ (0,1)`, `F(F←(p)) = p`. -/
private lemma cdf_quantile' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    cdf μ (ResAllocGaps.quantile μ p) = p := by
  set S := {v : ℝ | p ≤ cdf μ v} with hS
  have hne : S.Nonempty := by
    obtain ⟨v, hv⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists
    exact ⟨v, hv.le⟩
  have hbdd : BddBelow S := by
    obtain ⟨v0, hv0⟩ :=
      Filter.eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0))
    refine ⟨v0, fun v hv => ?_⟩
    by_contra h
    push Not at h
    have := hv0 v h.le
    simp only [hS, mem_ofPred_eq] at hv
    linarith
  have hclosed : IsClosed S := isClosed_le continuous_const hcont
  have hmem : ResAllocGaps.quantile μ p ∈ S := hclosed.csInf_mem hne hbdd
  apply le_antisymm _ hmem
  by_contra h
  push Not at h
  set q := ResAllocGaps.quantile μ p
  have hev : ∀ᶠ v in nhdsWithin q (Iio q), p < cdf μ v :=
    ((hcont.continuousAt (x := q)).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds h)
  obtain ⟨v, hv1, hv2⟩ := (hev.and self_mem_nhdsWithin).exists
  have : q ≤ v := csInf_le hbdd hv1.le
  exact absurd hv2 (not_lt.mpr this)
/-- Gumbel lower bound for CE: for every integer `d ≥ 2`, eventually
`V^ce(n, k) ≥ k (1 - 1/d) U(n / (d k))`. -/
private lemma ce_lower_ev (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ) {k : ℕ} (hk : 1 ≤ k) {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ n : ℕ in atTop, (k : ℝ) * (1 - 1 / d) * U μ (1 / (d * k) * n) ≤ ceVal μ n k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨N0, -⟩ : ∃ N0 : ℕ, N0 = 0 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((d : ℝ) * k * ((N0 : ℝ) + 2) + d * k)
  filter_upwards [eventually_ge_atTop M] with n hn
  have hnM : (M : ℝ) ≤ n := by exact_mod_cast hn
  set m := n / d with hm
  have hmn : m ≤ n := Nat.div_le_self n d
  have hdm : d * m ≤ n := Nat.mul_div_le n d
  have hm1 : (n : ℝ) < d * (m + 1) := by
    have := Nat.lt_mul_div_succ n (show 0 < d by omega)
    exact_mod_cast this
  have hdpos : (0 : ℝ) < d := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hnbig : (d : ℝ) * k * ((N0 : ℝ) + 2) + d * k < n := lt_of_lt_of_le hM hnM
  have hN0' : (0 : ℝ) ≤ N0 := Nat.cast_nonneg N0
  have hkm : k ≤ m := by
    have : (k : ℝ) < m + 1 := by
      have h1 : (d : ℝ) * k < d * (m + 1) := by
        have : (0 : ℝ) ≤ d * k * ((N0 : ℝ) + 2) := by positivity
        linarith
      exact lt_of_mul_lt_mul_left h1 hdpos.le
    have : k < m + 1 := by exact_mod_cast this
    omega
  set s := 1 / (d * k) * (n : ℝ) with hs
  have hsN : (N0 : ℝ) + 2 ≤ s := by
    rw [hs, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ d * k := by positivity
    nlinarith
  have hs1 : 1 < s := by linarith
  have hsm : s ≤ ((m : ℝ) + 1) / k := by
    rw [hs, le_div_iff₀ hkpos]
    have : 1 / (d * k) * (n : ℝ) * k = n / d := by field_simp
    rw [this, div_le_iff₀ hdpos]; linarith
  have hUs0 : 0 ≤ U μ s := by
    unfold U
    have hs0 : 0 < s := by linarith
    apply quantile_nonneg μ hμ
    · rw [sub_pos, div_lt_one hs0]; exact hs1
    · have : 0 < 1 / s := by positivity
      linarith
  have hsu : U μ s ≤ U μ (((m : ℝ) + 1) / k) := U_mono' μ hs1 hsm
  have hq : ResAllocGaps.quantile μ (1 - (k : ℝ) / ((m : ℝ) + 1)) = U μ (((m : ℝ) + 1) / k) := by
    unfold U; rw [one_div_div]
  have hlow := ce_lower μ hμ hcont hmean hk hkm (n - m) k le_rfl
  rw [Nat.add_sub_cancel' hmn, hq] at hlow
  have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub hmn]
  rw [hcast, show (m : ℝ) + ((n : ℝ) - m) = n by ring] at hlow
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ d * k * ((N0 : ℝ) + 2) := by positivity
    have : (0 : ℝ) ≤ d * k := by positivity
    linarith
  -- (n - m)/n ≥ 1 - 1/d
  have hfrac : 1 - 1 / (d : ℝ) ≤ ((n : ℝ) - m) / n := by
    have hdm' : (d : ℝ) * m ≤ n := by exact_mod_cast hdm
    rw [le_div_iff₀ hnpos]
    have : (m : ℝ) ≤ n / d := by rw [le_div_iff₀ hdpos]; linarith
    have : (1 : ℝ) / d * n = n / d := by ring
    nlinarith
  have hfrac0 : 0 ≤ 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    linarith
  have hu0 : 0 ≤ U μ (((m : ℝ) + 1) / k) := le_trans hUs0 hsu
  calc (k : ℝ) * (1 - 1 / d) * U μ s
      ≤ (k : ℝ) * (((n : ℝ) - m) / n) * U μ (((m : ℝ) + 1) / k) := by
        have := mul_le_mul hfrac hsu hUs0 (le_trans hfrac0 hfrac)
        nlinarith
    _ = U μ (((m : ℝ) + 1) / k) * k * ((n : ℝ) - m) / n := by ring
    _ ≤ ceVal μ n k := hlow

/-- `V^ce(n, k) ≤ k x*`: each accepted reward is at most `x*`. -/
private lemma ce_le_kxs (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) {xs : ℝ} (hxs0 : 0 ≤ xs) (hle : ∀ᵐ x ∂μ, x ≤ xs) :
    ∀ n k : ℕ, ceVal μ n k ≤ k * xs := by
  have hI : ∀ τ : ℝ, ∫ x in Ici τ, x ∂μ ≤ xs * μ.real (Ici τ) := by
    intro τ
    have h := setIntegral_mono_ae (s := Ici τ) hmean.integrableOn (integrableOn_const
      (C := xs) (hs := measure_ne_top _ _)) hle
    rw [setIntegral_const, smul_eq_mul] at h
    linarith
  have hsum : ∀ τ : ℝ, μ.real (Ici τ) + μ.real (Iio τ) = 1 := by
    intro τ
    rw [← compl_Ici, measureReal_compl measurableSet_Ici]; simp
  have hall : ∫ x, x ∂μ ≤ xs := by
    have h := integral_mono_ae hmean (integrable_const xs) hle
    simpa using h
  intro n
  induction n with
  | zero => intro k; simp only [ceVal]; positivity
  | succ t ih =>
    intro k
    cases k with
    | zero => simp [ceVal]
    | succ j =>
      rw [ceVal]
      split_ifs
      · obtain ⟨q, hq⟩ : ∃ q : ℝ,
            q = ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
        rw [← hq]
        have h1 := hI q
        have h4 := measureReal_nonneg (μ := μ) (s := Ici q)
        have h5 := measureReal_nonneg (μ := μ) (s := Iio q)
        have h6 := hsum q
        have e2 := mul_le_mul_of_nonneg_right (ih j) h4
        have e3 := mul_le_mul_of_nonneg_right (ih (j + 1)) h5
        have h7 : ((j : ℝ) + 1) * xs * (μ.real (Ici q) + μ.real (Iio q)) = ((j : ℝ) + 1) * xs := by
          rw [h6, mul_one]
        push_cast at e2 e3 ⊢
        nlinarith
      · have := ih j
        push_cast at this ⊢
        linarith

/-- Leading order: `V^ce(n, k) → k x*`. -/
private lemma part1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    (γ xs : ℝ) (hxs0 : 0 < xs) (hle : ∀ᵐ x ∂μ, x ≤ xs)
    (hapos : ∀ t : ℝ, 1 < t → 0 < xs - U μ t)
    (hreg : ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => (xs - U μ (c * t)) / (xs - U μ t)) atTop
      (nhds (c ^ γ)))
    (hUn : Tendsto (fun n : ℕ => U μ n) atTop (nhds xs)) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => ceVal μ n k) atTop (nhds (k * xs)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hxsU : Tendsto (fun n : ℕ => xs - U μ n) atTop (nhds 0) := by
    have := (tendsto_const_nhds (x := xs)).sub hUn; rwa [sub_self] at this
  have hUc : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => U μ (c * n)) atTop (nhds xs) := by
    intro c hc
    have h := ((hreg c hc).comp tendsto_natCast_atTop_atTop).mul hxsU
    rw [mul_zero] at h
    have h' := (tendsto_const_nhds (x := xs)).sub h
    rw [sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have : 0 < xs - U μ n := hapos n (by exact_mod_cast hn)
    simp only [Function.comp_apply]
    rw [div_mul_cancel₀ _ this.ne']
    ring
  rw [tendsto_order]
  constructor
  · intro l hl
    by_cases hl0 : l < 0
    · exact Eventually.of_forall fun n => lt_of_lt_of_le hl0 (ceVal_nonneg μ hμ n k)
    push Not at hl0
    have hkx : 0 < (k : ℝ) * xs := by positivity
    have hkl : 0 < (k : ℝ) * xs - l := by linarith
    obtain ⟨d, hd⟩ := exists_nat_gt ((k : ℝ) * xs / ((k : ℝ) * xs - l) + 2)
    have hd2 : 2 ≤ d := by
      have : (2 : ℝ) < d := by
        have : 0 ≤ (k : ℝ) * xs / ((k : ℝ) * xs - l) := by positivity
        linarith
      exact_mod_cast this.le
    have hdpos : (0 : ℝ) < d := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    have hAl : l < (k : ℝ) * (1 - 1 / d) * xs := by
      have h1 : (k : ℝ) * xs / d < (k : ℝ) * xs - l := by
        rw [div_lt_iff₀ hdpos]
        have : (k : ℝ) * xs / ((k : ℝ) * xs - l) < d := by linarith
        rw [div_lt_iff₀ hkl] at this
        nlinarith
      have : (k : ℝ) * (1 - 1 / d) * xs = k * xs - k * xs / d := by
        rw [mul_sub, mul_one, sub_mul, mul_one_div, div_mul_eq_mul_div]
      rw [this]; linarith
    have hlim := (hUc (1 / (d * k)) (by positivity)).const_mul ((k : ℝ) * (1 - 1 / d))
    filter_upwards [ce_lower_ev μ hμ hcont hmean hk hd2, hlim.eventually (lt_mem_nhds hAl)]
      with n h1 h2
    exact lt_of_lt_of_le h2 h1
  · intro u hu
    exact Eventually.of_forall fun n => lt_of_le_of_lt (ce_le_kxs μ hmean hxs0.le hle n k) hu

/-- The forcing term of (72): `k(x* - q_{n,k})/A(n) - n ∫_{q_{n,k}} F̄ / A(n) → k^{1-γ}/(1-γ)`. -/
private lemma drift_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (γ xs : ℝ) (hγ1 : γ < 1)
    (A : ℕ → ℝ) (hApos : ∀ n, 0 < A n)
    (hAU : Tendsto (fun n : ℕ => A n / (xs - U μ n)) atTop (nhds 1))
    (hapos : ∀ t : ℝ, 1 < t → 0 < xs - U μ t)
    (hreg : ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => (xs - U μ (c * t)) / (xs - U μ t)) atTop
      (nhds (c ^ γ)))
    (hkar : Tendsto (fun s : ℝ => (∫ u in Ioi (xs - s), tailF μ u) / (s * tailF μ (xs - s)))
      (nhdsWithin 0 (Ioi 0)) (nhds (-γ / (1 - γ))))
    (hUn : Tendsto (fun n : ℕ => U μ n) atTop (nhds xs)) (K : ℕ) (hK : 1 ≤ K) :
    Tendsto (fun n : ℕ => (K : ℝ) * (xs - ResAllocGaps.quantile μ (1 - (K : ℝ) / n)) / A n -
      (n : ℝ) * (∫ u in Ioi (ResAllocGaps.quantile μ (1 - (K : ℝ) / n)), tailF μ u) / A n) atTop
      (nhds ((K : ℝ) ^ (1 - γ) / (1 - γ))) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / (K : ℝ) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hq : ∀ n : ℕ, 0 < n → ResAllocGaps.quantile μ (1 - (K : ℝ) / n) = U μ (c * n) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    unfold U
    congr 2
    rw [hcdef]; field_simp
  have hxsU : Tendsto (fun n : ℕ => xs - U μ n) atTop (nhds 0) := by
    have := (tendsto_const_nhds (x := xs)).sub hUn; rwa [sub_self] at this
  have h2 : Tendsto (fun n : ℕ => (xs - U μ n) / A n) atTop (nhds 1) := by
    have := hAU.inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    show (A n / (xs - U μ n))⁻¹ = _
    rw [inv_div]
  have hA0 : Tendsto A atTop (nhds 0) := by
    have := hAU.mul hxsU
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have : 0 < xs - U μ n := hapos n (by exact_mod_cast hn)
    rw [div_mul_cancel₀ _ this.ne']
  have h3 : Tendsto (fun n : ℕ => (xs - U μ (c * n)) / A n) atTop (nhds (c ^ γ)) := by
    have := ((hreg c hc).comp tendsto_natCast_atTop_atTop).mul h2
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have : 0 < xs - U μ n := hapos n (by exact_mod_cast hn)
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ this.ne']
  have hev : ∀ᶠ n : ℕ in atTop, 1 < c * n := by
    filter_upwards [eventually_gt_atTop K] with n hn
    have : (K : ℝ) < n := by exact_mod_cast hn
    rw [hcdef, div_mul_eq_mul_div, one_mul, one_lt_div hK0]; exact this
  have hs : Tendsto (fun n : ℕ => xs - U μ (c * n)) atTop (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := h3.mul hA0
      rw [mul_zero] at this
      refine this.congr' (Eventually.of_forall fun n => ?_)
      exact div_mul_cancel₀ _ (hApos n).ne'
    · filter_upwards [hev] with n hn using hapos _ hn
  have hk := hkar.comp hs
  have hlim := (h3.const_mul (K : ℝ)).sub ((hk.mul h3).const_mul (K : ℝ))
  have heq : (K : ℝ) * c ^ γ - (K : ℝ) * (-γ / (1 - γ) * c ^ γ) =
      (K : ℝ) ^ (1 - γ) / (1 - γ) := by
    have hcg : c ^ γ = (K : ℝ) ^ (-γ) := by
      rw [hcdef, one_div, Real.inv_rpow hK0.le, Real.rpow_neg hK0.le]
    have hKK : (K : ℝ) ^ (1 - γ) = K * K ^ (-γ) := by
      rw [sub_eq_add_neg, Real.rpow_add hK0, Real.rpow_one]
    have h1γ : (1 - γ) ≠ 0 := by intro h; linarith
    rw [hcg, hKK]; field_simp; ring
  rw [heq] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev, eventually_gt_atTop K] with n hn hnK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hKn : (K : ℝ) < n := by exact_mod_cast hnK
  have hpos : 0 < xs - U μ (c * n) := hapos _ hn
  have hA := hApos n
  rw [hq n (by omega)]
  have htail : tailF μ (U μ (c * n)) = K / n := by
    rw [← hq n (by omega)]
    unfold tailF
    have hp0 : 0 < 1 - (K : ℝ) / n := by rw [sub_pos, div_lt_one hn0]; exact hKn
    have hp1 : 1 - (K : ℝ) / n < 1 := by
      have : 0 < (K : ℝ) / n := by positivity
      linarith
    rw [cdf_quantile' μ hcont _ hp0 hp1]; ring
  simp only [Function.comp_apply, sub_sub_cancel, htail]
  field_simp

set_option maxHeartbeats 1000000 in
/-- Endpoint-scale expansion of the CE deficiency: `(k x* - V^ce(n, k))/A(n) → w_k` (Appendix C.7,
via (68)–(72) and Lemma C.3, by induction on `k`). -/
private lemma part2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    (γ : ℝ) (hγ1 : -1 < γ) (hγ' : γ < 1) (xs : ℝ) (hxs0 : 0 ≤ xs) (hle : ∀ᵐ x ∂μ, x ≤ xs)
    (A : ℕ → ℝ) (hApos : ∀ n, 0 < A n)
    (hAU : Tendsto (fun n : ℕ => A n / (xs - U μ n)) atTop (nhds 1))
    (hAs : Tendsto (fun n : ℕ => (n : ℝ) * (1 - A (n - 1) / A n)) atTop (nhds γ))
    (hapos : ∀ t : ℝ, 1 < t → 0 < xs - U μ t)
    (hreg : ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => (xs - U μ (c * t)) / (xs - U μ t)) atTop
      (nhds (c ^ γ)))
    (hkar : Tendsto (fun s : ℝ => (∫ u in Ioi (xs - s), tailF μ u) / (s * tailF μ (xs - s)))
      (nhdsWithin 0 (Ioi 0)) (nhds (-γ / (1 - γ))))
    (hUn : Tendsto (fun n : ℕ => U μ n) atTop (nhds xs)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ => ((k : ℝ) * xs - ceVal μ n k) / A n) atTop
      (nhds (wSeq γ k)) := by
  have h1γ : (1 - γ) ≠ 0 := by intro h; linarith
  have hr : Tendsto (fun n : ℕ => A (n - 1) / A n) atTop (nhds 1) := by
    have h := hAs.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [mul_comm ((n : ℝ)) _, mul_assoc, mul_inv_cancel₀ this.ne', mul_one]
    ring
  intro k
  induction k with
  | zero =>
    have h0 : ∀ n : ℕ, (((0 : ℕ) : ℝ) * xs - ceVal μ n 0) / A n = 0 := fun n => by
      simp [ceVal_zero]
    simp only [h0]
    have : wSeq γ 0 = 0 := by simp [wSeq]
    rw [this]; exact tendsto_const_nhds
  | succ k ih =>
    obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have hK1 : 1 ≤ Kr := by rw [hKr]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ,
        x = fun n => (((k + 1 : ℕ) : ℝ) * xs - ceVal μ n (k + 1)) / A n := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, y = fun n => ((k : ℝ) * xs - ceVal μ n k) / A n := ⟨_, rfl⟩
    rw [← hy] at ih
    rw [← hx]
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ,
        c = fun n : ℕ => (n : ℝ) * (1 - A (n - 1) / A n) + Kr * (A (n - 1) / A n) := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, β = fun n : ℕ => Kr * (A (n - 1) / A n) * y (n - 1) +
        (Kr * (xs - ResAllocGaps.quantile μ (1 - Kr / n)) / A n -
          (n : ℝ) * (∫ u in Ioi (ResAllocGaps.quantile μ (1 - Kr / n)), tailF μ u) / A n) :=
      ⟨_, rfl⟩
    have hdc := drift_const μ hcont γ xs hγ' A hApos hAU hapos hreg hkar hUn (k + 1) (by omega)
    rw [← hKr] at hdc
    -- the recursion (68) divided by `A(n)`
    have hid : ∀ᶠ n : ℕ in atTop, x n = x (n - 1) * (1 - c n / n) + β n / n := by
      filter_upwards [eventually_gt_atTop (k + 1)] with n hn
      have h66 := lemma_6_6 μ hμ hcont hmean n (k + 1) (by omega) (by omega) hn.le
      simp only [if_pos hn, Nat.add_sub_cancel] at h66
      rw [← hKr] at h66
      have hA1 := hApos n
      have hA2 := hApos (n - 1)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [hx, hc, hβ, hy]
      simp only
      rw [← hKr, h66]
      have hKk : Kr = (k : ℝ) + 1 := by rw [hKr]; push_cast; ring
      obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ResAllocGaps.quantile μ (1 - Kr / n) := ⟨_, rfl⟩
      obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ u in Ioi (ResAllocGaps.quantile μ (1 - Kr / n)), tailF μ u :=
        ⟨_, rfl⟩
      rw [← hI, ← hQ]
      rw [hKk]
      field_simp
      ring
    have hcl : Tendsto c atTop (nhds (γ + Kr)) := by
      rw [hc]
      have := hAs.add (hr.const_mul Kr)
      rwa [mul_one] at this
    have hβl : Tendsto β atTop (nhds (Kr * wSeq γ k + Kr ^ (1 - γ) / (1 - γ))) := by
      rw [hβ]
      have := ((hr.const_mul Kr).mul (ih.comp (tendsto_sub_atTop_nat 1))).add hdc
      rw [mul_one] at this
      exact this
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = γ + Kr := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Kr * wSeq γ k + Kr ^ (1 - γ) / (1 - γ) := ⟨_, rfl⟩
    rw [← ha] at hcl
    rw [← hb] at hβl
    have hapos' : 0 < a := by rw [ha]; linarith
    have hx0 : ∀ n, 0 ≤ x n := by
      intro n
      rw [hx]
      have := ce_le_kxs μ hmean hxs0 hle n (k + 1)
      exact div_nonneg (by linarith) (hApos n).le
    -- boundedness
    obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = |b| + 1 := ⟨_, rfl⟩
    have hbB : b < B := by rw [hBdef]; linarith [le_abs_self b]
    have hB0 : 0 < B := by rw [hBdef]; linarith [abs_nonneg b]
    obtain ⟨N1, hN1⟩ := exists_nat_ge (a + 1 + B)
    have hstep : ∀ᶠ n : ℕ in atTop, (2 * B / a ≤ x (n - 1) → x n ≤ x (n - 1)) ∧
        (x (n - 1) < 2 * B / a → x n ≤ 2 * B / a + 1) := by
      filter_upwards [hid, hcl.eventually (Ioi_mem_nhds (show a / 2 < a by linarith)),
        hcl.eventually (Iio_mem_nhds (show a < a + 1 by linarith)),
        hβl.eventually (Iio_mem_nhds hbB), eventually_ge_atTop (max N1 1)] with n h1 h2 h3 h4 h5
      have hnN : (N1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) h5
      have hn0 : (0 : ℝ) < n := by
        have : 1 ≤ n := le_trans (le_max_right _ _) h5
        exact_mod_cast this
      try simp only [mem_Ioi, mem_Iio] at h2 h3 h4
      have hx1 := hx0 (n - 1)
      have hdiff : x n - x (n - 1) = (β n - x (n - 1) * c n) / n := by
        rw [h1]; field_simp; ring
      constructor
      · intro hM
        have hMa : B ≤ x (n - 1) * (a / 2) := by
          have : 2 * B / a * (a / 2) = B := by field_simp
          have := mul_le_mul_of_nonneg_right hM (show 0 ≤ a / 2 by linarith)
          linarith
        have hxc : x (n - 1) * (a / 2) ≤ x (n - 1) * c n :=
          mul_le_mul_of_nonneg_left h2.le hx1
        have : (β n - x (n - 1) * c n) / n ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hn0.le
        linarith
      · intro hM
        have hcn : c n / n ≤ 1 := by rw [div_le_one hn0]; linarith
        have hcn0 : 0 ≤ c n / n := div_nonneg (by linarith) hn0.le
        have e1 : x (n - 1) * (1 - c n / n) ≤ x (n - 1) := by
          have := mul_le_mul_of_nonneg_left (show 1 - c n / n ≤ 1 by linarith) hx1
          linarith
        have e2 : β n / n ≤ 1 := by
          rw [div_le_one hn0]; linarith
        rw [h1]; linarith
    obtain ⟨C, hC⟩ := bdd_of_cap x hx0 (2 * B / a) hstep
    have hrec : Tendsto (fun n : ℕ => (n : ℝ) * (x n - x (n - 1)) + a * x (n - 1) - b) atTop
        (nhds 0) := by
      have e1 : Tendsto (fun n : ℕ => (a - c n) * x (n - 1)) atTop (nhds 0) := by
        have hab : Tendsto (fun n : ℕ => |a - c n| * C) atTop (nhds 0) := by
          have := ((tendsto_const_nhds (x := a)).sub hcl).abs.mul_const C
          rwa [sub_self, abs_zero, zero_mul] at this
        refine squeeze_zero_norm (fun n => ?_) hab
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
      have e2 := hβl.sub_const b
      rw [sub_self] at e2
      have := e1.add e2
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [hid, eventually_gt_atTop 0] with n h1 hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [h1]; field_simp; ring
    have hfin := lemma_C_3 a b hapos' x ⟨C, hC⟩ hrec
    have hw : b / a = wSeq γ (k + 1) := by
      rw [ha, hb]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have : Kr = 1 := by rw [hKr]; simp
        rw [this]
        have hw0 : wSeq γ 0 = 0 := by simp [wSeq]
        have hw1 : wSeq γ (0 + 1) = (1 - γ ^ 2)⁻¹ := by simp [wSeq]
        rw [hw0, hw1, Real.one_rpow, mul_zero, zero_add, div_div,
          show (1 - γ) * (γ + 1) = 1 - γ ^ 2 by ring, one_div]
      · rw [wSeq, if_neg (by omega), hKr]
        push_cast
        ring
    rw [← hw]
    exact hfin

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x))
    (γ : ℝ) (hγ : γ < 0) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ))
    (xs : ℝ) (hxs : IsRightEndpoint μ xs) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => ceVal μ n k) atTop (nhds (k * xs)) ∧
    (-1 < γ →
      (fun n : ℕ => ceVal μ n k - (k * xs - wSeq γ k * (xs - U μ n)))
        =o[atTop] (fun n : ℕ => xs - U μ n)) := by
  obtain ⟨hapos, hreg⟩ := weibull_endpoint_regVar μ hμ γ hγ hD xs hxs
  obtain ⟨-, hkar⟩ := weibull_tail_integral μ hμ γ hγ hD xs hxs
  obtain ⟨A, hApos, hAU, hAs, -⟩ := weibull_dp_normalization μ hμ γ hγ hD xs hxs
  obtain ⟨xs', hxs0', hxs', hUn⟩ := rightEndpoint_of_neg μ hμ γ hγ hD
  rw [endpoint_unique μ hxs' hxs] at hxs0' hUn
  have hle := ae_le_endpoint μ hxs
  have hmean : Integrable (fun x : ℝ => x) μ := by
    refine Integrable.of_mem_Icc 0 xs measurable_id.aemeasurable ?_
    filter_upwards [hle, ae_nonneg_of μ hμ] with x h1 h2
    exact ⟨h2, h1⟩
  refine ⟨part1 μ hμ hcont hmean γ xs hxs0' hle hapos hreg hUn k hk, fun hγ1 => ?_⟩
  have h := part2 μ hμ hcont hmean γ hγ1 (by linarith) xs hxs0'.le hle A hApos hAU hAs hapos
    hreg hkar hUn k
  rw [isLittleO_iff_tendsto']
  · have h1 := (tendsto_const_nhds (x := wSeq γ k)).sub (h.mul hAU)
    rw [mul_one, sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have h0 : 0 < xs - U μ n := hapos n (by exact_mod_cast hn)
    have := hApos n
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 1] with n hn h0
    exact absurd h0 (hapos n (by exact_mod_cast hn)).ne'
