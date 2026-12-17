-- Prove2me | solution 1 for MultiunitProphetEVT.quantile_ERV
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:08:48.669384+00:00
-- url     : https://prove2.me/submissions/732648a4-555f-4f02-b0ae-122d77cc8521

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

/-- Galois connection of the quantile at a level `p ∈ (0,1)`. -/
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

/-- `U` is monotone on `(1, ∞)`. -/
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

/-- The limit function `D_γ(y)`. -/
private noncomputable def Dg (γ y : ℝ) : ℝ := if γ = 0 then Real.log y else (y ^ γ - 1) / γ

private lemma evdCDF_continuousAt {γ x : ℝ} (hx : 0 < 1 + γ * x) : ContinuousAt (evdCDF γ) x := by
  by_cases h : γ = 0
  · subst h
    have : evdCDF 0 = fun x => Real.exp (-Real.exp (-x)) := by
      funext x; simp [evdCDF]
    rw [this]; fun_prop
  · have hev : (fun x : ℝ => Real.exp (-((1 + γ * x) ^ (-1 / γ)))) =ᶠ[nhds x] evdCDF γ := by
      have hopen : IsOpen {x : ℝ | 0 < 1 + γ * x} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hx] with z hz
      simp only [evdCDF, if_neg h, if_pos (show 0 < 1 + γ * z from hz)]
    refine ContinuousAt.congr ?_ hev
    have h1 : ContinuousAt (fun x : ℝ => 1 + γ * x) x := by fun_prop
    have h2 : ContinuousAt (fun x : ℝ => (1 + γ * x) ^ (-1 / γ)) x :=
      h1.rpow_const (Or.inl hx.ne')
    exact (h2.neg).rexp

private lemma one_add_mul_Dg_pos {γ y : ℝ} (hy : 0 < y) : 0 < 1 + γ * Dg γ y := by
  unfold Dg
  split_ifs with h
  · simp [h]
  · field_simp; ring_nf; positivity

private lemma rpow_neg_inv_self {γ y : ℝ} (hy : 0 < y) (h0 : γ ≠ 0) : (y ^ γ) ^ (-1 / γ) = 1 / y := by
  rw [← Real.rpow_mul hy.le, show γ * (-1 / γ) = -1 by field_simp, Real.rpow_neg_one, one_div]

/-- Comparison of `G_γ` with `exp(-1/y)` on both sides of `D_γ(y)`. -/
private lemma evdCDF_gt_of_gt {γ y x : ℝ} (hy : 0 < y) (hx : Dg γ y < x) :
    Real.exp (-(1 / y)) < evdCDF γ x := by
  unfold Dg at hx
  unfold evdCDF
  have hyγ : 0 < y ^ γ := Real.rpow_pos_of_pos hy γ
  by_cases h0 : γ = 0
  · simp only [h0, if_true] at hx ⊢
    rw [Real.exp_lt_exp, neg_lt_neg_iff]
    calc Real.exp (-x) < Real.exp (-Real.log y) := by rw [Real.exp_lt_exp]; linarith
      _ = 1 / y := by rw [Real.exp_neg, Real.exp_log hy, one_div]
  simp only [h0, if_false] at hx ⊢
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hlt : 1 + γ * x < y ^ γ := by
      have := (div_lt_iff_of_neg hneg).mp hx; linarith
    have hnp : ¬ 0 < γ := not_lt.mpr hneg.le
    by_cases h1 : 0 < 1 + γ * x
    · rw [if_pos h1, Real.exp_lt_exp, neg_lt_neg_iff, ← rpow_neg_inv_self hy h0]
      have hexp : 0 < -1 / γ := by rw [neg_div]; exact neg_pos.mpr (div_neg_of_pos_of_neg one_pos hneg)
      exact Real.rpow_lt_rpow h1.le hlt hexp
    · rw [if_neg h1, if_neg hnp, Real.exp_lt_one_iff]
      have : 0 < 1 / y := by positivity
      linarith
  · have hlt : y ^ γ < 1 + γ * x := by
      have := (div_lt_iff₀ hpos).mp hx; linarith
    have h1 : 0 < 1 + γ * x := by linarith
    rw [if_pos h1, Real.exp_lt_exp, neg_lt_neg_iff, ← rpow_neg_inv_self hy h0]
    have hexp : -1 / γ < 0 := by rw [neg_div]; exact neg_neg_of_pos (by positivity)
    exact Real.rpow_lt_rpow_of_neg hyγ hlt hexp

private lemma evdCDF_lt_of_lt {γ y x : ℝ} (hy : 0 < y) (hx : x < Dg γ y) :
    evdCDF γ x < Real.exp (-(1 / y)) := by
  unfold Dg at hx
  unfold evdCDF
  have hyγ : 0 < y ^ γ := Real.rpow_pos_of_pos hy γ
  by_cases h0 : γ = 0
  · simp only [h0, if_true] at hx ⊢
    rw [Real.exp_lt_exp, neg_lt_neg_iff]
    calc 1 / y = Real.exp (-Real.log y) := by rw [Real.exp_neg, Real.exp_log hy, one_div]
      _ < Real.exp (-x) := by rw [Real.exp_lt_exp]; linarith
  simp only [h0, if_false] at hx ⊢
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hlt : y ^ γ < 1 + γ * x := by
      have := (lt_div_iff_of_neg hneg).mp hx; linarith
    have h1 : 0 < 1 + γ * x := by linarith
    rw [if_pos h1, Real.exp_lt_exp, neg_lt_neg_iff, ← rpow_neg_inv_self hy h0]
    have hexp : 0 < -1 / γ := by rw [neg_div]; exact neg_pos.mpr (div_neg_of_pos_of_neg one_pos hneg)
    exact Real.rpow_lt_rpow hyγ.le hlt hexp
  · have hlt : 1 + γ * x < y ^ γ := by
      have := (lt_div_iff₀ hpos).mp hx; linarith
    by_cases h1 : 0 < 1 + γ * x
    · rw [if_pos h1, Real.exp_lt_exp, neg_lt_neg_iff, ← rpow_neg_inv_self hy h0]
      have hexp : -1 / γ < 0 := by rw [neg_div]; exact neg_neg_of_pos (by positivity)
      exact Real.rpow_lt_rpow_of_neg h1 hlt hexp
    · rw [if_neg h1, if_pos hpos]
      exact Real.exp_pos _

private lemma seq_quantile_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 < a n)
    (hconv : BalkemaDeHaan.ExpDomain.WeakConvergenceNat
      (fun n x => (cdf μ (a n * x + b n)) ^ n) (evdCDF γ))
    (y : ℝ) (hy : 0 < y) :
    Tendsto (fun n : ℕ => (U μ (n * y) - b n) / a n) atTop (nhds (Dg γ y)) := by
  rw [tendsto_order]
  set D := Dg γ y with hDdef
  have hD := one_add_mul_Dg_pos (γ := γ) hy
  have hopen : IsOpen {x : ℝ | 0 < 1 + γ * x} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen D hD
  have hin : ∀ x, |x - D| < δ → 0 < 1 + γ * x := fun x hx =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hx)
  have hny : Tendsto (fun n : ℕ => (n : ℝ) * y) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hy
  have hlevel : ∀ n : ℕ, 1 < (n : ℝ) * y →
      0 < 1 - 1 / ((n : ℝ) * y) ∧ 1 - 1 / ((n : ℝ) * y) < 1 := by
    intro n hn
    have hpos : 0 < (n : ℝ) * y := by linarith
    refine ⟨by rw [sub_pos, div_lt_one hpos]; exact hn, ?_⟩
    have : 0 < 1 / ((n : ℝ) * y) := by positivity
    linarith
  constructor
  · intro l hl
    set x := max (D - δ / 2) ((l + D) / 2) with hxdef
    have hxD : x < D := max_lt (by linarith) (by linarith)
    have hlx : l < x := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hxin : 0 < 1 + γ * x := hin x (by
      rw [abs_lt]; constructor
      · linarith [le_max_left (D - δ / 2) ((l + D) / 2)]
      · linarith)
    have hG := evdCDF_lt_of_lt hy hxD
    have hF := hconv x (evdCDF_continuousAt hxin)
    set m := (evdCDF γ x + Real.exp (-(1 / y))) / 2 with hm
    have hlim : Tendsto (fun n : ℕ => (1 + (-(1 / y)) / n) ^ n) atTop
        (nhds (Real.exp (-(1 / y)))) := Real.tendsto_one_add_div_pow_exp _
    filter_upwards [hF.eventually (gt_mem_nhds (show evdCDF γ x < m by linarith)),
      hlim.eventually (lt_mem_nhds (show m < Real.exp (-(1 / y)) by linarith)),
      hny.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with n h1 h2 h3 hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hp : (1 + (-(1 / y)) / n) = 1 - 1 / ((n : ℝ) * y) := by field_simp; ring
    rw [hp] at h2
    obtain ⟨hp0, hp1⟩ := hlevel n h3
    have hFlt : cdf μ (a n * x + b n) < 1 - 1 / ((n : ℝ) * y) := by
      by_contra hc; push Not at hc
      have := pow_le_pow_left₀ hp0.le hc n
      linarith
    have hU : a n * x + b n < U μ (n * y) := by
      by_contra hc; push Not at hc
      have := (quantile_le_iff μ hp0 hp1 _).mp hc
      linarith
    have := mul_lt_mul_of_pos_right hlx (ha n)
    rw [lt_div_iff₀ (ha n)]; linarith
  · intro u hu
    set x := min (D + δ / 2) ((D + u) / 2) with hxdef
    have hxD : D < x := lt_min (by linarith) (by linarith)
    have hux : x < u := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hxin : 0 < 1 + γ * x := hin x (by
      rw [abs_lt]; constructor
      · linarith
      · linarith [min_le_left (D + δ / 2) ((D + u) / 2)])
    have hG := evdCDF_gt_of_gt hy hxD
    have hF := hconv x (evdCDF_continuousAt hxin)
    filter_upwards [hF.eventually (lt_mem_nhds hG),
      hny.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with n h1 h3 hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    obtain ⟨hp0, hp1⟩ := hlevel n h3
    have hbound : (1 - 1 / ((n : ℝ) * y)) ^ n ≤ Real.exp (-(1 / y)) := by
      have h := Real.add_one_le_exp (-(1 / ((n : ℝ) * y)))
      calc (1 - 1 / ((n : ℝ) * y)) ^ n ≤ (Real.exp (-(1 / ((n : ℝ) * y)))) ^ n :=
            pow_le_pow_left₀ hp0.le (by linarith) n
        _ = Real.exp (-(1 / y)) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
    have hFgt : 1 - 1 / ((n : ℝ) * y) ≤ cdf μ (a n * x + b n) := by
      by_contra hc; push Not at hc
      have := pow_le_pow_left₀ (cdf_nonneg μ _) hc.le n
      linarith
    have hU : U μ (n * y) ≤ a n * x + b n := (quantile_le_iff μ hp0 hp1 _).mpr hFgt
    have := mul_lt_mul_of_pos_right hux (ha n)
    rw [div_lt_iff₀ (ha n)]; linarith

private lemma Dg_continuousAt (γ : ℝ) {y : ℝ} (hy : 0 < y) : ContinuousAt (Dg γ) y := by
  unfold Dg
  by_cases h : γ = 0
  · simp only [h, if_true]; exact Real.continuousAt_log hy.ne'
  · simp only [h, if_false]
    exact ((Real.continuousAt_rpow_const y γ (Or.inl hy.ne')).sub continuousAt_const).div_const _

private lemma Dg_one (γ : ℝ) : Dg γ 1 = 0 := by unfold Dg; split_ifs <;> simp

/-- Interpolation from integers to reals for a function monotone on `(1,∞)`. -/
private lemma real_extension (U' : ℝ → ℝ) (hmono : ∀ s t : ℝ, 1 < s → s ≤ t → U' s ≤ U' t)
    (D : ℝ → ℝ) (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hseq : ∀ y, 0 < y → Tendsto (fun n : ℕ => (U' (n * y) - b n) / a n) atTop (nhds (D y)))
    (y : ℝ) (hy : 0 < y) (hDc : ContinuousAt D y) :
    Tendsto (fun t : ℝ => (U' (t * y) - b ⌊t⌋₊) / a ⌊t⌋₊) atTop (nhds (D y)) := by
  have hfl : Tendsto (fun t : ℝ => ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hny : ∀ c : ℝ, 0 < c → ∀ᶠ t : ℝ in atTop, 1 < (⌊t⌋₊ : ℝ) * c := by
    intro c hc
    exact hfl.eventually ((tendsto_natCast_atTop_atTop.atTop_mul_const hc).eventually
      (eventually_gt_atTop 1))
  rw [tendsto_order]; constructor
  · intro l hl
    filter_upwards [((hseq y hy).comp hfl).eventually (lt_mem_nhds hl), hny y hy,
      eventually_ge_atTop 0] with t h1 h2 ht
    simp only [Function.comp] at h1
    have hle : (⌊t⌋₊ : ℝ) * y ≤ t * y := mul_le_mul_of_nonneg_right (Nat.floor_le ht) hy.le
    have hU := hmono _ _ h2 hle
    have : (U' (⌊t⌋₊ * y) - b ⌊t⌋₊) / a ⌊t⌋₊ ≤ (U' (t * y) - b ⌊t⌋₊) / a ⌊t⌋₊ :=
      div_le_div_of_nonneg_right (by linarith) (ha _).le
    linarith
  · intro u hu
    have hseqy : Tendsto (fun k : ℕ => y * (1 + 1 / ((k : ℝ) + 1))) atTop (nhds y) := by
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_add (1 : ℝ)).const_mul y
      simpa using h
    obtain ⟨k, hk⟩ := ((hDc.tendsto.comp hseqy).eventually (gt_mem_nhds hu)).exists
    simp only [Function.comp] at hk
    set δ : ℝ := 1 / ((k : ℝ) + 1) with hδ
    have hδpos : 0 < δ := by positivity
    set y' := y * (1 + δ) with hy'
    have hy'pos : 0 < y' := by positivity
    have hfl2 : ∀ᶠ t : ℝ in atTop, (k : ℝ) + 1 ≤ ⌊t⌋₊ :=
      hfl.eventually ((tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _))
    filter_upwards [((hseq y' hy'pos).comp hfl).eventually (gt_mem_nhds hk), hny y hy,
      eventually_ge_atTop 0, hfl2] with t h1 h2 ht h3
    simp only [Function.comp] at h1
    have hn1 : (⌊t⌋₊ : ℝ) * δ ≥ 1 := by
      rw [hδ, mul_one_div, ge_iff_le, one_le_div (by positivity)]; exact h3
    have ht1 : t ≤ (⌊t⌋₊ : ℝ) * (1 + δ) := by
      have := (Nat.lt_floor_add_one t).le; nlinarith
    have hle : t * y ≤ (⌊t⌋₊ : ℝ) * y' := by
      rw [hy']; nlinarith
    have hle0 : (⌊t⌋₊ : ℝ) * y ≤ t * y := mul_le_mul_of_nonneg_right (Nat.floor_le ht) hy.le
    have hU := hmono _ _ (lt_of_lt_of_le h2 hle0) hle
    have : (U' (t * y) - b ⌊t⌋₊) / a ⌊t⌋₊ ≤ (U' (⌊t⌋₊ * y') - b ⌊t⌋₊) / a ⌊t⌋₊ :=
      div_le_div_of_nonneg_right (by linarith) (ha _).le
    linarith

/-- de Haan–Ferreira, Theorem 1.1.6, (1) ⇒ (2): extended regular variation of `U`. -/
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ a : ℝ → ℝ, (∀ t, 0 < a t) ∧ ∀ y : ℝ, 0 < y →
      Tendsto (fun t : ℝ => (U μ (t * y) - U μ t) / a t) atTop
        (nhds (if γ = 0 then Real.log y else (y ^ γ - 1) / γ)) := by
  obtain ⟨a, b, ha, hconv⟩ := hD
  refine ⟨fun t => a ⌊t⌋₊, fun t => ha _, fun y hy => ?_⟩
  have hseq := seq_quantile_limit μ γ a b ha hconv
  have hmono : ∀ s t : ℝ, 1 < s → s ≤ t → U μ s ≤ U μ t := fun s t hs hst => U_mono μ hs hst
  have h1 := real_extension (U μ) hmono (Dg γ) a b ha hseq y hy (Dg_continuousAt γ hy)
  have h2 := real_extension (U μ) hmono (Dg γ) a b ha hseq 1 one_pos (Dg_continuousAt γ one_pos)
  rw [Dg_one] at h2
  have := h1.sub h2
  rw [sub_zero] at this
  refine this.congr (fun t => ?_)
  simp only [mul_one]
  ring

