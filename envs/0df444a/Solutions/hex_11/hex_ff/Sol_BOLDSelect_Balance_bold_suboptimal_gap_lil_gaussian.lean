-- Prove2me | solution 1 for BOLDSelect.Balance.bold_suboptimal_gap_lil_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:30:12.24853+00:00
-- url     : https://prove2.me/submissions/d6b3c5cb-afa9-467b-afed-0775d1be0a07

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_94.hex_66.Thm_BOLDSelect_Balance_normal_starvation_margin
import Theorems.hex_37.hex_36.Thm_BOLDSelect_Balance_bold_window_length_gaussian
import Theorems.hex_29.hex_90.Thm_BOLDSelect_Balance_bold_normal_total_balance_proportions
import Theorems.hex_bc.hex_fd.Thm_BOLDSelect_Balance_bold_sampleMean_lil_rate_gaussian
import Theorems.hex_f2.hex_ef.Thm_BOLDSelect_Balance_bold_learns_normal_optimal_allocation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma w4_ratio (δ δ' d d' e : ℝ) (hδ' : δ' ≠ 0) (he0 : 0 ≤ e) (he : e ≤ |δ'| / 2)
    (hd : |d - δ| ≤ e) (hd' : |d' - δ'| ≤ e) :
    |d ^ 2 / d' ^ 2 - δ ^ 2 / δ' ^ 2| ≤ 12 * (|δ| + |δ'|) ^ 3 / δ' ^ 4 * e := by
  have hA : 0 < |δ'| := abs_pos.2 hδ'
  set A := |δ| + |δ'| with hAdef
  have hA0 : |δ'| ≤ A := by simp only [hAdef]; linarith [abs_nonneg δ]
  have hd'1 : |δ'| / 2 ≤ |d'| := by
    have := abs_sub_abs_le_abs_sub δ' d'
    rw [abs_sub_comm] at this; linarith
  have hd'0 : d' ≠ 0 := by intro h; rw [h, abs_zero] at hd'1; linarith
  have hd2 : δ' ^ 2 / 4 ≤ d' ^ 2 := by
    have : (|δ'| / 2) ^ 2 ≤ |d'| ^ 2 := pow_le_pow_left₀ (by positivity) hd'1 2
    rw [div_pow, sq_abs, sq_abs] at this; linarith
  have key : d ^ 2 / d' ^ 2 - δ ^ 2 / δ' ^ 2 =
      (d * δ' - δ * d') * (d * δ' + δ * d') / (d' ^ 2 * δ' ^ 2) := by
    field_simp; ring
  have hden : 0 < d' ^ 2 * δ' ^ 2 := by positivity
  rw [key, abs_div, abs_mul, abs_of_pos hden]
  have h1 : |d * δ' - δ * d'| ≤ e * A := by
    have : d * δ' - δ * d' = (d - δ) * δ' - δ * (d' - δ') := by ring
    rw [this]
    calc |(d - δ) * δ' - δ * (d' - δ')| ≤ |(d - δ) * δ'| + |δ * (d' - δ')| := abs_sub _ _
      _ = |d - δ| * |δ'| + |δ| * |d' - δ'| := by rw [abs_mul, abs_mul]
      _ ≤ e * |δ'| + |δ| * e := add_le_add (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hd' (abs_nonneg _))
      _ = e * A := by simp only [hAdef]; ring
  have h2 : |d * δ' + δ * d'| ≤ 3 * A ^ 2 := by
    have hd1 : |d| ≤ A := by
      have := abs_sub_abs_le_abs_sub d δ; simp only [hAdef]; linarith
    have hd2' : |d'| ≤ 2 * A := by
      have := abs_sub_abs_le_abs_sub d' δ'; linarith
    calc |d * δ' + δ * d'| ≤ |d * δ'| + |δ * d'| := abs_add_le _ _
      _ = |d| * |δ'| + |δ| * |d'| := by rw [abs_mul, abs_mul]
      _ ≤ A * A + A * (2 * A) := add_le_add (mul_le_mul hd1 hA0 (abs_nonneg _) (by positivity))
          (mul_le_mul (by simp only [hAdef]; linarith [abs_nonneg δ']) hd2' (abs_nonneg _) (by positivity))
      _ = 3 * A ^ 2 := by ring
  rw [div_le_iff₀ hden]
  have h3 : |d * δ' - δ * d'| * |d * δ' + δ * d'| ≤ e * A * (3 * A ^ 2) :=
    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h4 : δ' ^ 4 / 4 ≤ d' ^ 2 * δ' ^ 2 := by
    have := mul_le_mul_of_nonneg_right hd2 (sq_nonneg δ'); nlinarith
  have h5 : 12 * A ^ 3 / δ' ^ 4 * e * (δ' ^ 4 / 4) = e * A * (3 * A ^ 2) := by
    field_simp; ring
  have h6 : 0 ≤ 12 * A ^ 3 / δ' ^ 4 * e := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 h6]

lemma w4_argmax {M : ℕ} (θ : Fin M → ℝ) (b : Fin M) (h : ∀ x, x ≠ b → θ x < θ b) :
    argmaxSet θ = {b} := by
  ext y
  simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hy; by_contra hne; exact absurd (hy b) (not_le.2 (h y hne))
  · rintro rfl z; by_cases hz : z = y
    · rw [hz]
    · exact (h z hz).le

lemma w4_h_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log (Real.log n) / n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => Real.log (Real.log n) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have : 1 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      exact div_nonneg (Real.log_nonneg this) (by linarith)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have : 1 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := Real.log_le_sub_one_of_pos (show 0 < Real.log n by linarith)
      linarith
  have := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at this
  exact this

lemma w4_exp2 : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 1]

lemma w4_loglog (n : ℕ) (hn : 8 ≤ n) :
    Real.log 2 ≤ Real.log (Real.log n) ∧
      Real.log (Real.log (2 * n)) ≤ 2 * Real.log (Real.log n) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact w4_exp2.trans hn'
  have h1 : Real.log 2 ≤ Real.log (Real.log n) := Real.log_le_log (by norm_num) hlogn
  refine ⟨h1, ?_⟩
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  have h2 : Real.log (2 * n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have h3 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  calc Real.log (Real.log (2 * n)) ≤ Real.log (2 * Real.log n) := Real.log_le_log h3 h2
    _ = Real.log 2 + Real.log (Real.log n) := Real.log_mul (by norm_num) (by linarith)
    _ ≤ 2 * Real.log (Real.log n) := by linarith

lemma w4_hmono (t0 t : ℕ) (h8 : 8 ≤ t0) (h1 : t0 ≤ t) (h2 : (t : ℝ) ≤ 2 * t0) :
    Real.sqrt (Real.log (Real.log t) / t) ≤ 2 * Real.sqrt (Real.log (Real.log t0) / t0) := by
  obtain ⟨hl2, hll⟩ := w4_loglog t0 h8
  have ht0r : (8 : ℝ) ≤ t0 := by exact_mod_cast h8
  have htr : (t0 : ℝ) ≤ t := by exact_mod_cast h1
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a1 : Real.log (Real.log t) ≤ Real.log (Real.log (2 * t0)) :=
    Real.log_le_log hlogt (Real.log_le_log (by linarith) h2)
  have a2 : Real.log (Real.log t) / t ≤ 4 * (Real.log (Real.log t0) / t0) := by
    calc Real.log (Real.log t) / t ≤ 2 * Real.log (Real.log t0) / t :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 2 * Real.log (Real.log t0) / t0 :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) htr
      _ ≤ 4 * (Real.log (Real.log t0) / t0) := by
          rw [mul_div_assoc]
          have : 0 ≤ Real.log (Real.log t0) / t0 := div_nonneg (by linarith) (by linarith)
          linarith
  calc Real.sqrt (Real.log (Real.log t) / t) ≤ Real.sqrt (4 * (Real.log (Real.log t0) / t0)) :=
        Real.sqrt_le_sqrt a2
    _ = 2 * Real.sqrt (Real.log (Real.log t0) / t0) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma w4_band {M : ℕ} (N : Fin M → ℝ) (s : Fin M → ℝ≥0) (xstar : Fin M) (t : ℝ) (ht : 0 < t)
    (C' : ℝ) (h : |(N xstar / t) ^ 2 / s xstar - ∑ x ∈ Finset.univ.erase xstar, (N x / t) ^ 2 / s x|
      ≤ C' / t) :
    |∑ x ∈ Finset.univ.erase xstar, N x ^ 2 / s x - N xstar ^ 2 / s xstar| ≤ |C'| * t := by
  have e1 : ∀ x, (N x / t) ^ 2 / (s x : ℝ) = N x ^ 2 / s x / t ^ 2 := fun x => by ring
  simp_rw [e1] at h
  rw [← Finset.sum_div, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2),
    div_le_iff₀ (by positivity)] at h
  rw [abs_sub_comm]
  have : C' / t * t ^ 2 = C' * t := by field_simp
  rw [this] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht.le)

lemma w4_cnt_succ {M : ℕ} (xs : ℕ → Fin M) (t : ℕ) (z : Fin M) :
    sampleCount xs (t + 1) z = sampleCount xs t z + if xs t = z then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma w4_const {M : ℕ} (xs : ℕ → Fin M) (x : Fin M) (t : ℕ) :
    ∀ n, (∀ m, t ≤ m → m < t + n → xs m ≠ x) → sampleCount xs (t + n) x = sampleCount xs t x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [← add_assoc, w4_cnt_succ, if_neg (h _ (by omega) (by omega)), add_zero]
    exact ih (fun m h1 h2 => h m h1 (by omega))

set_option maxHeartbeats 1600000 in
lemma w4_path {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hX : IsBOLD Fam θ0 w xs)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (h7 : α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ))
    (h8 : ∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
        (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y))
    (hconv : ∀ x, Tendsto (fun n => (sampleCount xs n x : ℝ) / n) atTop (𝓝 (α x)))
    (C : ℝ) (hlil : ∀ᶠ n : ℕ in atTop, ∀ x,
      |sampleMean θ0 w xs n x - μ x| ≤ C * Real.sqrt (Real.log (Real.log n) / n))
    (C' : ℝ) (hband : ∀ᶠ n : ℕ in atTop,
      |((sampleCount xs n xstar : ℝ) / n) ^ 2 / s xstar -
        ∑ x ∈ Finset.univ.erase xstar, ((sampleCount xs n x : ℝ) / n) ^ 2 / s x| ≤ C' / n)
    (z : Fin M) (hz : z ≠ xstar) :
    ∃ K : ℝ, ∀ᶠ t0 : ℕ in atTop, ∀ t1 : ℕ, xs t0 = z → t0 < t1 →
      (∀ t, t0 < t → t < t1 → xs t ≠ z) →
      (t1 : ℝ) - t0 ≤ K * Real.sqrt (t0 * Real.log (Real.log t0)) := by
  classical
  have hsp : ∀ x, (0 : ℝ) < s x := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  set Y := (Finset.univ.erase xstar).erase z with hYdef
  set δ : Fin M → ℝ := fun x => μ x - μ xstar with hδ
  have hδz : δ z ≠ 0 := sub_ne_zero.2 (hxstar z hz).ne
  set q : Fin M → ℝ := fun y => δ y ^ 2 / δ z ^ 2 with hq
  have hq0 : ∀ y, 0 ≤ q y := fun y => by simp only [hq]; positivity
  set r : Fin M → ℝ := fun y => max (q y - 1) 0 with hr
  have hm0 := normal_starvation_margin s hs μ xstar (fun x hx => (hxstar x hx).ne) α hα h7 h8 z hz
  set m0 := (s xstar : ℝ) ^ 2 / α xstar ^ 3 * ∑ y ∈ Y, α y ^ 3 / (s y : ℝ) ^ 2 *
    max ((μ y - μ xstar) ^ 2 / (μ z - μ xstar) ^ 2 - 1) 0 with hm0def
  set f : ℝ → ℝ := fun ε => (s xstar : ℝ) ^ 2 / (α xstar - ε) ^ 3 *
    ∑ y ∈ Y, ((α y + ε) * (1 + ε)) ^ 3 * (r y + ε) / (s y : ℝ) ^ 2 with hfdef
  have hf0 : f 0 = m0 := by
    simp only [hfdef, hm0def, hr, hq, hδ, sub_zero, add_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl (fun y _ => by ring)
  have hfc : ContinuousAt f 0 := by
    have h1 : ContinuousAt (fun ε : ℝ => (s xstar : ℝ) ^ 2 / (α xstar - ε) ^ 3) 0 := by
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      simp only [sub_zero]; exact pow_ne_zero 3 (hα xstar).ne'
    have h2 : Continuous (fun ε : ℝ =>
        ∑ y ∈ Y, ((α y + ε) * (1 + ε)) ^ 3 * (r y + ε) / (s y : ℝ) ^ 2) := by
      fun_prop
    exact h1.mul h2.continuousAt
  set κ := (1 - m0) / 2 with hκ
  have hκpos : 0 < κ := by linarith
  have hfev : ∀ᶠ ε in 𝓝 (0 : ℝ), f ε < 1 - κ := by
    have : f 0 < 1 - κ := by rw [hf0]; linarith
    exact hfc.eventually (gt_mem_nhds this)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (f ε < 1 - κ ∧ ε < α xstar / 2 ∧ ε < α z / 2 ∧ ε < 1 / 2) ∧ ε ∈ Set.Ioi 0 := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    apply nhdsWithin_le_nhds
    exact hfev.and ((gt_mem_nhds (by linarith [hα xstar] : (0 : ℝ) < α xstar / 2)).and
      ((gt_mem_nhds (by linarith [hα z] : (0 : ℝ) < α z / 2)).and (gt_mem_nhds (by norm_num))))
  obtain ⟨ε, ⟨hfε, hε1, hε2, hε3⟩, hε0⟩ := hev.exists
  have hε0' : 0 < ε := hε0
  set lst := α xstar - ε with hlst
  set lz := α z - ε with hlz
  set uz := α z + ε with huz
  set u : Fin M → ℝ := fun y => (α y + ε) * (1 + ε) with hu
  set ρp : Fin M → ℝ := fun y => r y + ε with hρp
  set R : ℝ := ∑ y ∈ Y, q y + 2 with hR
  set β : ℝ := 2 * |C'| with hβ
  set L : ℝ := ∑ y ∈ Y, 12 * (|δ y| + |δ z|) ^ 3 / δ z ^ 4 with hL
  set C1 : ℝ := |C| with hC1
  have hL0 : 0 ≤ L := Finset.sum_nonneg (fun y _ => by positivity)
  have hC10 : 0 ≤ C1 := abs_nonneg _
  have hR0 : 0 ≤ R := by
    have := Finset.sum_nonneg (fun y (_ : y ∈ Y) => hq0 y); simp only [hR]; linarith
  obtain ⟨G0, G1, hG⟩ := bold_window_length_gaussian Fam s hs hFam θ0 w xs hX xstar z hz lst lz uz
    β κ R u (by simp only [hlst]; linarith) (by simp only [hlz]; linarith)
    (by simp only [huz]; linarith [hα z]) (by positivity) hκpos hR0
    (fun y => by simp only [hu]; have := hα y; positivity)
  set hh : ℕ → ℝ := fun n => Real.sqrt (Real.log (Real.log n) / n) with hhdef
  have hh0 : ∀ n, 0 ≤ hh n := fun n => Real.sqrt_nonneg _
  set ε2 := ε * min (α z) 1 / 8 with hε2def
  have hmin0 : 0 < min (α z) 1 := lt_min (hα z) one_pos
  have hε2pos : 0 < ε2 := by positivity
  have hε2le : ε2 ≤ ε / 8 := by
    simp only [hε2def]
    have := min_le_right (α z) 1
    have := mul_le_mul_of_nonneg_left this hε0'.le
    linarith
  have hε2le' : ε2 ≤ ε * α z / 8 := by
    simp only [hε2def]
    have := min_le_left (α z) 1
    have := mul_le_mul_of_nonneg_left this hε0'.le
    linarith
  set e0 := min (|δ z| / 2) (ε / (L + 1)) with he0
  have he0pos : 0 < e0 := lt_min (by positivity) (by positivity)
  have hhT : Tendsto (fun n => 2 * C1 * hh n) atTop (𝓝 0) := by
    have := w4_h_tendsto.const_mul (2 * C1)
    rw [mul_zero] at this; exact this
  have hev2 : ∀ᶠ t : ℕ in atTop,
      (∀ x, |(sampleCount xs t x : ℝ) / t - α x| < ε2) ∧
      (∀ x, |sampleMean θ0 w xs t x - μ x| ≤ C * hh t) ∧
      |((sampleCount xs t xstar : ℝ) / t) ^ 2 / s xstar -
        ∑ x ∈ Finset.univ.erase xstar, ((sampleCount xs t x : ℝ) / t) ^ 2 / s x| ≤ C' / t ∧
      2 * C1 * hh t < e0 ∧ (∀ x, x ≠ xstar → 2 * C1 * hh t < μ xstar - μ x) ∧
      (∀ x, 0 < sampleCount xs t x) ∧ 8 ≤ t ∧ 2 / (α z * ε) ≤ (t : ℝ) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and hlil (Filter.Eventually.and hband
      (Filter.Eventually.and (hhT.eventually (gt_mem_nhds he0pos)) (Filter.Eventually.and ?_
        (Filter.Eventually.and ?_ (Filter.Eventually.and (eventually_ge_atTop 8)
          (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)))))))
    · refine Filter.eventually_all.2 (fun x => ?_)
      have := (Metric.tendsto_nhds.1 (hconv x)) ε2 hε2pos
      filter_upwards [this] with t ht
      rwa [Real.dist_eq] at ht
    · refine Filter.eventually_all.2 (fun x => ?_)
      by_cases hx : x = xstar
      · exact Filter.Eventually.of_forall (fun t h => absurd hx h)
      · have hpos : 0 < μ xstar - μ x := by linarith [hxstar x hx]
        filter_upwards [hhT.eventually (gt_mem_nhds hpos)] with t ht _ using ht
    · refine Filter.eventually_all.2 (fun x => ?_)
      have h1 := (hconv x).eventually (lt_mem_nhds (hα x))
      filter_upwards [h1, eventually_ge_atTop 1] with t ht ht1
      have htp : (0 : ℝ) < t := by exact_mod_cast ht1
      have : (0 : ℝ) < sampleCount xs t x := by
        have := mul_pos ht htp
        rwa [div_mul_cancel₀ _ htp.ne'] at this
      exact_mod_cast this
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev2
  refine ⟨|G0| + |G1| * (6 * L * C1), ?_⟩
  filter_upwards [eventually_ge_atTop T] with t0 ht0 t1 hz0 h01 hno
  -- facts at all times ≥ T
  have hNb : ∀ t, T ≤ t → ∀ x, (α x - ε2) * t ≤ sampleCount xs t x ∧
      (sampleCount xs t x : ℝ) ≤ (α x + ε2) * t := by
    intro t ht x
    have h1 := ((hT t ht).1 x)
    have h8 := (hT t ht).2.2.2.2.2.2.1
    have htp : (0 : ℝ) < t := by have : (8 : ℝ) ≤ t := by exact_mod_cast h8
                                 linarith
    rw [abs_lt] at h1
    have e : (sampleCount xs t x : ℝ) = (sampleCount xs t x : ℝ) / t * t := by field_simp
    constructor
    · rw [e]; exact mul_le_mul_of_nonneg_right (by linarith only [h1.1]) htp.le
    · rw [e]; exact mul_le_mul_of_nonneg_right (by linarith only [h1.2]) htp.le
  have ht0_8 : 8 ≤ t0 := (hT t0 ht0).2.2.2.2.2.2.1
  have ht0r : (8 : ℝ) ≤ t0 := by exact_mod_cast ht0_8
  have ht0e : 2 / (α z * ε) ≤ (t0 : ℝ) := (hT t0 ht0).2.2.2.2.2.2.2
  have hT1 : T ≤ t1 := by omega
  -- z count in the window
  have hzcnt : sampleCount xs t1 z = sampleCount xs t0 z + 1 := by
    have e1 : sampleCount xs (t0 + 1) z = sampleCount xs t0 z + 1 := by
      rw [w4_cnt_succ, if_pos hz0]
    obtain ⟨n, hn⟩ : ∃ n, t1 = t0 + 1 + n := ⟨t1 - (t0 + 1), by omega⟩
    rw [hn, w4_const xs z (t0 + 1) n (fun m h3 h4 => hno m (by omega) (by omega)), e1]
  -- the window is short in ratio: t1 ≤ (1 + ε) t0
  have ht1r : (t1 : ℝ) ≤ (1 + ε) * t0 := by
    by_contra hcon
    push Not at hcon
    have a1 := (hNb t1 hT1 z).1
    have a2 := (hNb t0 ht0 z).2
    have hzR : (sampleCount xs t1 z : ℝ) = sampleCount xs t0 z + 1 := by
      rw [hzcnt]; push_cast; ring
    have hpos : 0 < α z - ε2 := by linarith [hα z]
    have a3 : (α z - ε2) * ((1 + ε) * t0) < (α z - ε2) * t1 := mul_lt_mul_of_pos_left hcon hpos
    have e : (α z - ε2) * ((1 + ε) * t0) = α z * t0 + α z * ε * t0 - ε2 * t0 - ε2 * ε * t0 := by ring
    have e2 : (α z + ε2) * t0 = α z * t0 + ε2 * t0 := by ring
    have b1 : ε2 * t0 ≤ ε * α z / 8 * t0 := mul_le_mul_of_nonneg_right hε2le' (by linarith)
    have b2 : ε2 * ε * t0 ≤ ε2 * t0 := by
      have : ε2 * ε ≤ ε2 := mul_le_of_le_one_right hε2pos.le (by linarith only [hε3])
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have b3 : 2 ≤ α z * ε * t0 := by
      rw [div_le_iff₀ (by have := hα z; positivity)] at ht0e; linarith
    have e3 : ε * α z / 8 * t0 = α z * ε * t0 / 8 := by ring
    linarith only [a1, a2, hzR, a3, e, e2, b1, b2, b3, e3]
  have ht12 : (t1 : ℝ) ≤ 2 * t0 := by
    have : ε * t0 ≤ 1 * t0 := mul_le_mul_of_nonneg_right (by linarith only [hε3]) (by linarith only [ht0r])
    linarith only [ht1r, this]
  have hTt : ∀ t, t0 ≤ t → t ≤ t1 → T ≤ t := fun t h _ => le_trans ht0 h
  -- leader
  have hlead : ∀ t, t0 ≤ t → t ≤ t1 →
      argmaxSet (sampleMean θ0 w xs t) = {xstar} ∧ ∀ x, 0 < sampleCount xs t x := by
    intro t h1 h2
    have hTt' := hT t (hTt t h1 h2)
    refine ⟨w4_argmax _ xstar (fun x hx => ?_), hTt'.2.2.2.2.2.1⟩
    have a1 := hTt'.2.1 x
    have a2 := hTt'.2.1 xstar
    have a3 := hTt'.2.2.2.2.1 x hx
    have a4 : C * hh t ≤ C1 * hh t := mul_le_mul_of_nonneg_right (le_abs_self C) (hh0 t)
    rw [abs_le] at a1 a2
    linarith
  -- ratio closeness
  have hρclose : ∀ t, t0 ≤ t → t ≤ t1 → ∀ y ∈ Y,
      |(sampleMean θ0 w xs t y - sampleMean θ0 w xs t xstar) ^ 2 /
          (sampleMean θ0 w xs t z - sampleMean θ0 w xs t xstar) ^ 2 - q y| ≤ L * (2 * C1 * hh t) := by
    intro t h1 h2 y hy
    have hTt' := hT t (hTt t h1 h2)
    have a4 : C * hh t ≤ C1 * hh t := mul_le_mul_of_nonneg_right (le_abs_self C) (hh0 t)
    have hd : ∀ x, |(sampleMean θ0 w xs t x - sampleMean θ0 w xs t xstar) - δ x| ≤ 2 * C1 * hh t := by
      intro x
      have a1 := hTt'.2.1 x
      have a2 := hTt'.2.1 xstar
      simp only [hδ]
      rw [abs_le] at a1 a2 ⊢
      constructor <;> linarith
    have he : 2 * C1 * hh t ≤ |δ z| / 2 := (le_of_lt hTt'.2.2.2.1).trans (min_le_left _ _)
    have hw := w4_ratio (δ y) (δ z) _ _ (2 * C1 * hh t) hδz (by have := hh0 t; positivity) he (hd y) (hd z)
    have hLy : 12 * (|δ y| + |δ z|) ^ 3 / δ z ^ 4 ≤ L :=
      Finset.single_le_sum (f := fun y => 12 * (|δ y| + |δ z|) ^ 3 / δ z ^ 4)
        (fun y _ => by positivity) hy
    refine hw.trans ?_
    exact mul_le_mul_of_nonneg_right hLy (by have := hh0 t; positivity)
  have hLe0 : L * (2 * C1 * hh t0) ≤ ε := by
    have h1 : 2 * C1 * hh t0 ≤ ε / (L + 1) :=
      (le_of_lt (hT t0 ht0).2.2.2.1).trans (min_le_right _ _)
    have h2 : L * (2 * C1 * hh t0) ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left h1 hL0
    have h3 : L * (ε / (L + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith only [hL0])]; linarith only [hε0']
    linarith only [h2, h3]
  set η := 6 * L * C1 * hh t0 with hη
  have hη0 : 0 ≤ η := by have := hh0 t0; positivity
  have hmain := hG t0 t1 η ρp (by omega) h01 hη0 hlead hz0 hno
    (by simp only [hlst]; linarith [(hNb t0 ht0 xstar).1, show (α xstar - ε) * t0 ≤ (α xstar - ε2) * t0
      from mul_le_mul_of_nonneg_right (by linarith) (by linarith)])
    (by simp only [hlz]; linarith [(hNb t0 ht0 z).1, show (α z - ε) * t0 ≤ (α z - ε2) * t0
      from mul_le_mul_of_nonneg_right (by linarith) (by linarith)])
    (by simp only [huz]; linarith [(hNb t0 ht0 z).2, show (α z + ε2) * t0 ≤ (α z + ε) * t0
      from mul_le_mul_of_nonneg_right (by linarith) (by linarith)])
    ?_ ?_ ?_ hfε.le
  · rw [hη] at hmain
    have hS : hh t0 * t0 = Real.sqrt (t0 * Real.log (Real.log t0)) := by
      have hl := (w4_loglog t0 ht0_8).1
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      simp only [hhdef]
      rw [show (t0 : ℝ) * Real.log (Real.log t0) = Real.log (Real.log t0) / t0 * t0 ^ 2 by
        field_simp, Real.sqrt_mul (div_nonneg (by linarith) (by linarith)), Real.sqrt_sq (by linarith)]
    have hS1 : 1 ≤ Real.sqrt (t0 * Real.log (Real.log t0)) := by
      have hl := (w4_loglog t0 ht0_8).1
      have hl2 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have : (1 : ℝ) ≤ t0 * Real.log (Real.log t0) := by
        have := mul_le_mul ht0r (show (0.69 : ℝ) ≤ Real.log (Real.log t0) by linarith only [hl, hl2])
          (by norm_num) (by linarith only [ht0r])
        linarith only [this]
      have := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_one] at this
    set S := Real.sqrt (t0 * Real.log (Real.log t0))
    have e : G1 * (6 * L * C1 * hh t0) * t0 = G1 * (6 * L * C1) * (hh t0 * t0) := by ring
    rw [e, hS] at hmain
    have k1 : G0 ≤ |G0| * S := (le_abs_self G0).trans (le_mul_of_one_le_right (abs_nonneg _) hS1)
    have k2 : G1 * (6 * L * C1) * S ≤ |G1| * (6 * L * C1) * S := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith only [hmain, k1, k2, show (|G0| + |G1| * (6 * L * C1)) * S =
      |G0| * S + |G1| * (6 * L * C1) * S by ring]
  · intro y hy
    have hyz : y ≠ z := Finset.ne_of_mem_erase hy
    have hqR : q y ≤ ∑ y ∈ Y, q y := Finset.single_le_sum (f := q) (fun y _ => hq0 y) hy
    have hr0 : 0 ≤ r y := le_max_right _ _
    have hrq : r y ≤ q y := max_le (by linarith) (hq0 y)
    have hc0 := hρclose t0 le_rfl h01.le y hy
    rw [abs_le] at hc0
    refine ⟨?_, by simp only [hρp]; linarith, by simp only [hρp, hR]; linarith, ?_, ?_, ?_⟩
    · have a1 := (hNb t1 hT1 y).2
      have : (α y + ε2) * t1 ≤ (α y + ε) * ((1 + ε) * t0) :=
        mul_le_mul (by linarith) ht1r (by positivity) (by linarith [hα y])
      simp only [hu]
      linarith only [a1, this, show (α y + ε) * ((1 + ε) * t0) = (α y + ε) * (1 + ε) * t0 by ring]
    · simp only [hρp]
      have : q y - 1 ≤ r y := le_max_left _ _
      linarith
    · simp only [hR]; linarith
    · intro t h1 h2
      have hc1 := hρclose t h1.le h2.le y hy
      have hm := w4_hmono t0 t ht0_8 h1.le (by
        have : (t : ℝ) ≤ t1 := by exact_mod_cast h2.le
        linarith)
      have k1 : L * (2 * C1 * hh t) ≤ L * (2 * C1 * (2 * hh t0)) := by
        apply mul_le_mul_of_nonneg_left _ hL0
        exact mul_le_mul_of_nonneg_left hm (by positivity)
      rw [abs_le] at hc1
      rw [abs_le, hη]
      constructor
      · linarith only [hc0.1, hc0.2, hc1.1, hc1.2, k1]
      · linarith only [hc0.1, hc0.2, hc1.1, hc1.2, k1]
  · have := w4_band (fun x => (sampleCount xs t0 x : ℝ)) s xstar t0 (by linarith) C'
      (hT t0 ht0).2.2.1
    refine this.trans ?_
    simp only [hβ]
    have := mul_nonneg (abs_nonneg C') (show (0 : ℝ) ≤ t0 by linarith only [ht0r])
    linarith only [this]
  · have hpos1 : (0 : ℝ) < t1 := by
      have : (t0 : ℝ) < t1 := by exact_mod_cast h01
      linarith
    have := w4_band (fun x => (sampleCount xs t1 x : ℝ)) s xstar t1 hpos1 C' (hT t1 hT1).2.2.1
    refine this.trans ?_
    simp only [hβ]
    have := mul_le_mul_of_nonneg_left ht12 (abs_nonneg C')
    linarith only [this]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ z, z ≠ xstar → ∃ K : ℝ, ∀ᶠ t0 : ℕ in atTop, ∀ t1 : ℕ,
      X t0 ω = z → t0 < t1 → (∀ t, t0 < t → t < t1 → X t ω ≠ z) →
      (t1 : ℝ) - t0 ≤ K * Real.sqrt (t0 * Real.log (Real.log t0)) := by
  obtain ⟨α, hα, -, h7, h8, hconv⟩ := bold_learns_normal_optimal_allocation hM P Fam s hs hFam μ hμ
    xstar hxstar W hW θ0 X hX
  have hlil := bold_sampleMean_lil_rate_gaussian hM P Fam s hs hFam μ hμ W hW θ0 X hX
  have hband := bold_normal_total_balance_proportions hM P Fam s hs hFam μ hμ xstar hxstar W hW
    θ0 X hX
  filter_upwards [hconv, hlil, hband] with ω h1 h2 h3
  intro z hz
  obtain ⟨C, hC⟩ := h2
  obtain ⟨C', hC'⟩ := h3
  exact w4_path Fam s hs hFam μ xstar hxstar θ0 (fun x k => W x k ω) (fun m => X m ω) (hX ω) α hα
    h7 h8 h1 C hC C' hC' z hz


