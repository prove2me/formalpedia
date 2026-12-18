-- Prove2me | solution 1 for MultiunitProphetEVT.weibull_endpoint_regVar
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:03:43.062905+00:00
-- url     : https://prove2.me/submissions/4d499012-5532-496d-a6e2-963408ae9fa0

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_1d.hex_0c.Thm_MultiunitProphetEVT_quantile_ERV
import Theorems.hex_be.hex_ca.Thm_MultiunitProphetEVT_rightEndpoint_of_neg

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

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

private lemma U_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) :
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

private lemma U_le_endpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] {xs : ℝ}
    (hxs : IsRightEndpoint μ xs) {t : ℝ} (ht : 1 < t) : U μ t ≤ xs := by
  unfold U
  have ht0 : 0 < t := by linarith
  rw [quantile_le_iff μ (by rw [sub_pos, div_lt_one ht0]; exact ht)
    (by have : 0 < 1 / t := by positivity
        linarith), hxs.1]
  have : 0 < 1 / t := by positivity
  linarith

private lemma endpoint_unique (μ : Measure ℝ) [IsProbabilityMeasure μ] {x y : ℝ}
    (hx : IsRightEndpoint μ x) (hy : IsRightEndpoint μ y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := hy.2 x h; rw [hx.1] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := hx.2 y h; rw [hy.1] at this; exact absurd this (lt_irrefl _)

/-- `U(t) → x*` along the reals. -/
private lemma U_tendsto_real (μ : Measure ℝ) [IsProbabilityMeasure μ] {xs : ℝ}
    (hxs : IsRightEndpoint μ xs) (hU : Tendsto (fun n : ℕ => U μ n) atTop (nhds xs)) :
    Tendsto (fun t : ℝ => U μ t) atTop (nhds xs) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hU.eventually (lt_mem_nhds hl))
    filter_upwards [eventually_ge_atTop ((N : ℝ) + 2)] with t ht
    have h := hN (N + 2) (by omega)
    push_cast at h
    exact lt_of_lt_of_le h (U_mono μ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) ht)
  · intro u hu
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact lt_of_le_of_lt (U_le_endpoint μ hxs ht) hu

private lemma two_rpow_lt_one {γ : ℝ} (hγ : γ < 0) : (2 : ℝ) ^ γ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hγ

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (γ : ℝ) (hγ : γ < 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (xs : ℝ) (hxs : IsRightEndpoint μ xs) :
    (∀ t : ℝ, 1 < t → 0 < xs - U μ t) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => (xs - U μ (c * t)) / (xs - U μ t)) atTop
        (nhds (c ^ γ)) := by
  have hγ0 : γ ≠ 0 := hγ.ne
  obtain ⟨a, ha, hlim0⟩ := quantile_ERV μ γ hD
  have hlim : ∀ y : ℝ, 0 < y →
      Tendsto (fun t : ℝ => (U μ (t * y) - U μ t) / a t) atTop (nhds ((y ^ γ - 1) / γ)) := by
    intro y hy; have := hlim0 y hy; rwa [if_neg hγ0] at this
  obtain ⟨xs', -, hxs', hUn⟩ := rightEndpoint_of_neg μ hμ γ hγ hD
  rw [endpoint_unique μ hxs' hxs] at hUn
  have hUr := U_tendsto_real μ hxs hUn
  set θ : ℝ := (2 : ℝ) ^ γ with hθ
  have hθ1 : θ < 1 := two_rpow_lt_one hγ
  have hθ0 : 0 < θ := by positivity
  set D2 : ℝ := (θ - 1) / γ with hD2
  have hD2pos : 0 < D2 := div_pos_of_neg_of_neg (by linarith) hγ
  -- a is regularly varying with index γ
  have haratio : ∀ x : ℝ, 0 < x → Tendsto (fun t : ℝ => a (t * x) / a t) atTop (nhds (x ^ γ)) := by
    intro x hx
    have h1 := hlim (x * 2) (by positivity)
    have h2 := hlim x hx
    have h3 := (hlim 2 two_pos).comp (tendsto_id.atTop_mul_const hx)
    have hlim' : Tendsto (fun t : ℝ => ((U μ (t * (x * 2)) - U μ t) / a t - (U μ (t * x) - U μ t) / a t) /
        ((U μ (t * x * 2) - U μ (t * x)) / a (t * x))) atTop
        (nhds ((((x * 2) ^ γ - 1) / γ - (x ^ γ - 1) / γ) / D2)) :=
      (h1.sub h2).div h3 hD2pos.ne'
    have hval : (((x * 2) ^ γ - 1) / γ - (x ^ γ - 1) / γ) / D2 = x ^ γ := by
      rw [hD2, Real.mul_rpow hx.le zero_le_two, ← hθ]
      have : θ - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hval] at hlim'
    refine hlim'.congr' ?_
    filter_upwards [h3.eventually (lt_mem_nhds hD2pos)] with t ht
    simp only [Function.comp, id] at ht
    have hne : U μ (t * x * 2) - U μ (t * x) ≠ 0 := by
      intro h0; rw [h0, zero_div] at ht; exact lt_irrefl _ ht
    have hat := ha t
    have hatx := ha (t * x)
    rw [show t * (x * 2) = t * x * 2 by ring]
    field_simp
    ring
  -- W(t) = (x* - U t)/a t → -1/γ
  have hW : Tendsto (fun t : ℝ => (xs - U μ t) / a t) atTop (nhds (-1 / γ)) := by
    rw [tendsto_order]
    constructor
    · intro l hl
      have hy : Tendsto (fun y : ℝ => (y ^ γ - 1) / γ) atTop (nhds ((0 - 1) / γ)) := by
        have := tendsto_rpow_neg_atTop (show 0 < -γ by linarith)
        rw [neg_neg] at this
        exact (this.sub_const 1).div_const γ
      rw [show ((0 : ℝ) - 1) / γ = -1 / γ by ring] at hy
      obtain ⟨y, hyl, hy1⟩ := ((hy.eventually (lt_mem_nhds hl)).and
        (eventually_gt_atTop (1 : ℝ))).exists
      filter_upwards [(hlim y (by linarith)).eventually (lt_mem_nhds hyl),
        eventually_gt_atTop (1 : ℝ)] with t ht ht1
      have hle : U μ (t * y) ≤ xs := U_le_endpoint μ hxs (by nlinarith)
      have hat := ha t
      rw [lt_div_iff₀ hat] at ht ⊢
      linarith
    · intro u hu
      -- choose η
      have hf : Tendsto (fun η : ℝ => (D2 + η) / (1 - θ - η)) (nhds 0)
          (nhds ((D2 + 0) / (1 - θ - 0))) :=
        ((tendsto_const_nhds.add tendsto_id).div ((tendsto_const_nhds).sub tendsto_id)
          (by linarith))
      have hval : (D2 + 0) / (1 - θ - 0) = -1 / γ := by
        rw [hD2]; have : 1 - θ ≠ 0 := by linarith
        field_simp; ring
      rw [hval] at hf
      have hev : ∀ᶠ η in nhdsWithin (0 : ℝ) (Ioi 0),
          (D2 + η) / (1 - θ - η) < u ∧ η < (1 - θ) / 2 ∧ 0 < η := by
        refine ((hf.eventually (gt_mem_nhds hu)).and
          (gt_mem_nhds (show (0 : ℝ) < (1 - θ) / 2 by linarith))).filter_mono
            nhdsWithin_le_nhds |>.and self_mem_nhdsWithin |>.mono ?_
        intro η h; exact ⟨h.1.1, h.1.2, h.2⟩
      obtain ⟨η, hηu, hη1, hη0⟩ := hev.exists
      set ρ := θ + η with hρ
      have hρ1 : ρ < 1 := by rw [hρ]; linarith
      have hρ0 : 0 < ρ := by rw [hρ]; linarith
      obtain ⟨T, hT⟩ := eventually_atTop.mp
        (((hlim 2 two_pos).eventually (gt_mem_nhds (show D2 < D2 + η by linarith))).and
          ((haratio 2 two_pos).eventually (gt_mem_nhds (show θ < ρ by rw [hρ]; linarith))))
      have hstep : ∀ s, max T 2 ≤ s →
          U μ (s * 2) - U μ s ≤ (D2 + η) * a s ∧ a (s * 2) ≤ ρ * a s := by
        intro s hs
        obtain ⟨h1, h2⟩ := hT s (le_trans (le_max_left _ _) hs)
        rw [div_lt_iff₀ (ha s)] at h1 h2
        exact ⟨h1.le, h2.le⟩
      filter_upwards [eventually_ge_atTop (max T 2)] with t ht
      have ht1 : 1 < t := by linarith [le_max_right T 2]
      have hpow : ∀ m : ℕ, max T 2 ≤ t * 2 ^ m := by
        intro m
        have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
        nlinarith [le_max_right T 2]
      have hind : ∀ M : ℕ, a (t * 2 ^ M) ≤ ρ ^ M * a t ∧
          U μ (t * 2 ^ M) - U μ t ≤ (D2 + η) * a t * ∑ m ∈ Finset.range M, ρ ^ m := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          obtain ⟨h1, h2⟩ := hstep _ (hpow M)
          rw [show t * 2 ^ M * 2 = t * 2 ^ (M + 1) by ring] at h1 h2
          rw [Finset.sum_range_succ]
          constructor
          · calc a (t * 2 ^ (M + 1)) ≤ ρ * a (t * 2 ^ M) := h2
              _ ≤ ρ * (ρ ^ M * a t) := by gcongr; exact ih.1
              _ = ρ ^ (M + 1) * a t := by ring
          · have hD2η : 0 ≤ D2 + η := by linarith
            have := mul_le_mul_of_nonneg_left ih.1 hD2η
            nlinarith [ih.2]
      have hsum : ∀ M : ℕ, U μ (t * 2 ^ M) - U μ t ≤ (D2 + η) * a t / (1 - ρ) := by
        intro M
        refine le_trans (hind M).2 ?_
        have hgeom : ∑ m ∈ Finset.range M, ρ ^ m ≤ 1 / (1 - ρ) := by
          have := geom_sum_eq hρ1.ne M
          have e : (ρ ^ M - 1) / (ρ - 1) = (1 - ρ ^ M) / (1 - ρ) := by
            rw [← neg_div_neg_eq]; ring_nf
          rw [this, e]
          have : 0 ≤ ρ ^ M := by positivity
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        have : 0 ≤ (D2 + η) * a t := mul_nonneg (by linarith) (ha t).le
        calc (D2 + η) * a t * ∑ m ∈ Finset.range M, ρ ^ m ≤ (D2 + η) * a t * (1 / (1 - ρ)) := by
              gcongr
          _ = (D2 + η) * a t / (1 - ρ) := by ring
      have hlimM : Tendsto (fun M : ℕ => U μ (t * 2 ^ M) - U μ t) atTop (nhds (xs - U μ t)) := by
        have : Tendsto (fun M : ℕ => t * 2 ^ M) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
            (by linarith)
        exact (hUr.comp this).sub_const _
      have hle : xs - U μ t ≤ (D2 + η) * a t / (1 - ρ) :=
        le_of_tendsto' hlimM hsum
      have hat := ha t
      rw [div_lt_iff₀ hat]
      have : (D2 + η) / (1 - ρ) < u := by rw [hρ, show 1 - (θ + η) = 1 - θ - η by ring]; exact hηu
      have h2 : (D2 + η) * a t / (1 - ρ) = (D2 + η) / (1 - ρ) * a t := by ring
      rw [h2] at hle
      nlinarith
  have hWpos : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
  have hev : ∀ᶠ t : ℝ in atTop, 0 < xs - U μ t := by
    filter_upwards [hW.eventually (lt_mem_nhds hWpos)] with t ht
    exact (div_pos_iff_of_pos_right (ha t)).mp ht
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    rcases le_or_gt T t with h | h
    · exact hT t h
    · have := hT T le_rfl
      have := U_mono μ ht h.le
      linarith
  · intro c hc
    have h1 := hW.comp (tendsto_id.const_mul_atTop hc)
    have h2 := haratio c hc
    have h3 := hW.inv₀ hWpos.ne'
    have := (h1.mul h2).mul h3
    rw [show -1 / γ * c ^ γ * (-1 / γ)⁻¹ = c ^ γ by field_simp] at this
    refine this.congr' ?_
    filter_upwards [hev] with t ht
    simp only [Function.comp, id, Pi.inv_apply]
    have := ha (c * t); have := ha t
    rw [show t * c = c * t by ring]
    field_simp
