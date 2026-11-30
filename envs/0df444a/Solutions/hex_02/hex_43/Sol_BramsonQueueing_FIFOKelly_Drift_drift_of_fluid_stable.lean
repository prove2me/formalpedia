-- Prove2me | solution 1 for BramsonQueueing.FIFOKelly.Drift.drift_of_fluid_stable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:50:26.224807+00:00
-- url     : https://prove2.me/submissions/08cb6201-85d9-4cf4-a3f8-032f4325670a

import Theorems.hex_f7.hex_cb.Thm_BramsonQueueing_FIFOKelly_Renewal_pathwise_bounds
import Theorems.hex_84.hex_a1.Thm_BramsonQueueing_FIFOKelly_Renewal_renewal_moments
import Theorems.hex_6a.hex_24.Thm_BramsonQueueing_FIFOKelly_Renewal_good_primitives_ae
import Theorems.hex_41.hex_30.Thm_BramsonQueueing_FIFOKelly_Renewal_network_moment

namespace BQ4_DR
open BramsonQueueing.FIFOKelly MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

lemma trunc_le (G L : ℝ≥0∞) (hL0 : L ≠ 0) (hLt : L ≠ ⊤) :
    G ≤ L + G ^ 2 / L := by
  by_cases h : G ≤ L
  · exact le_add_right h
  · push Not at h
    refine le_trans ?_ le_add_self
    rw [ENNReal.le_div_iff_mul_le (Or.inl hL0) (Or.inl hLt), sq]
    exact mul_le_mul_right h.le G

lemma sum_trunc_le {ι : Type*} [Fintype ι] (G : ι → ℝ≥0∞) (L : ℝ≥0∞) (hL0 : L ≠ 0)
    (hLt : L ≠ ⊤) : ∑ i, G i ≤ (Fintype.card ι : ℝ≥0∞) * L + ∑ i, G i ^ 2 / L := by
  calc ∑ i, G i ≤ ∑ i, (L + G i ^ 2 / L) := Finset.sum_le_sum fun i _ => trunc_le _ _ hL0 hLt
    _ = _ := by rw [Finset.sum_add_distrib]; simp

lemma f_split (f b S H M : ℝ≥0∞) (hf : f ≤ b + S + H) (S' : ℝ≥0∞) (hS : S ≤ M + S') :
    f ≤ min f (b + M) + S' + H := by
  by_cases h : f ≤ b + M
  · rw [min_eq_left h]; exact le_trans le_self_add (le_trans le_self_add le_rfl) |>.trans
      (by rw [add_assoc])
  · push Not at h
    rw [min_eq_right h.le]
    calc f ≤ b + S + H := hf
      _ ≤ b + (M + S') + H := by gcongr
      _ = b + M + S' + H := by ring

theorem ui_lemma {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (f : ℕ → Ω → ℝ≥0∞) (G : ℕ → ι → Ω → ℝ≥0∞) (H : ℕ → Ω → ℝ≥0∞)
    (b : ℝ≥0∞) (hb : b ≠ ⊤) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hf : ∀ n, AEMeasurable (f n) μ) (hGm : ∀ n i, AEMeasurable (G n i) μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0))
    (hdom : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, f n ω ≤ b + ∑ i, G n i ω + H n ω)
    (hG : ∀ᶠ n in atTop, ∀ i, ∫⁻ ω, G n i ω ^ 2 ∂μ ≤ C)
    (hH : Tendsto (fun n => ∫⁻ ω, H n ω ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, f n ω ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set m : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)

  have hL : ∃ L : ℕ, 0 < L ∧ m * C * ((L : ℝ≥0∞))⁻¹ ≤ ε / 3 := by
    have ht : Tendsto (fun L : ℕ => m * C * ((L : ℝ≥0∞))⁻¹) atTop (𝓝 (m * C * 0)) :=
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
        (Or.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC))
    rw [mul_zero] at ht
    have h3 : (0 : ℝ≥0∞) < ε / 3 := by
      apply ENNReal.div_pos hε.ne' (by norm_num)
    have := (ENNReal.tendsto_nhds_zero.1 ht) (ε / 3) h3
    obtain ⟨L, hL⟩ := (this.and (eventually_gt_atTop 0)).exists
    exact ⟨L, hL.2, hL.1⟩
  obtain ⟨L, hL0, hLb⟩ := hL
  set Le : ℝ≥0∞ := (L : ℝ≥0∞)
  have hLe0 : Le ≠ 0 := by simp [Le]; omega
  have hLet : Le ≠ ⊤ := ENNReal.natCast_ne_top _
  set M : ℝ≥0∞ := b + m * Le
  have hMt : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hb, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hLet⟩

  have hdct : Tendsto (fun n => ∫⁻ ω, min (f n ω) M ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n ω => min (f n ω) M) (f := fun _ => 0) (fun _ => M)
      (fun n => (hf n).min aemeasurable_const)
      (fun n => Filter.Eventually.of_forall fun ω => min_le_right _ _)
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top hMt (measure_ne_top _ _))
      (by filter_upwards [hlim] with ω hω
          simpa using hω.min (tendsto_const_nhds (x := M)))
    simpa using this
  have h3 : (0 : ℝ≥0∞) < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  filter_upwards [hdom, hG, (ENNReal.tendsto_nhds_zero.1 hdct) (ε / 3) h3,
    (ENNReal.tendsto_nhds_zero.1 hH) (ε / 3) h3] with n hdn hGn hdc hHn
  have hpt : ∀ᵐ ω ∂μ, f n ω ≤ min (f n ω) M + ∑ i, G n i ω ^ 2 / Le + H n ω := by
    filter_upwards [hdn] with ω hω
    exact f_split _ _ _ _ _ hω _ (sum_trunc_le _ _ hLe0 hLet)
  calc ∫⁻ ω, f n ω ∂μ ≤ ∫⁻ ω, (min (f n ω) M + ∑ i, G n i ω ^ 2 / Le + H n ω) ∂μ :=
        lintegral_mono_ae hpt
    _ = ∫⁻ ω, min (f n ω) M ∂μ + ∑ i, ∫⁻ ω, G n i ω ^ 2 / Le ∂μ + ∫⁻ ω, H n ω ∂μ := by
        rw [lintegral_add_left' (by
              exact ((hf n).min aemeasurable_const).add
                (Finset.aemeasurable_fun_sum _ fun i _ => ((hGm n i).pow_const 2).div_const _))]
        rw [lintegral_add_left' ((hf n).min aemeasurable_const)]
        rw [lintegral_finsetSum' _ fun i _ => ((hGm n i).pow_const 2).div_const _]
    _ ≤ ε / 3 + ∑ _i : ι, C * Le⁻¹ + ε / 3 := by
        gcongr with i
        · simp_rw [div_eq_mul_inv]
          rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hLe0)]
          gcongr
          exact hGn i
    _ = ε / 3 + m * C * Le⁻¹ + ε / 3 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := ENNReal.add_thirds ε

end BQ4_DR

namespace BQ4_DR
open BramsonQueueing.FIFOKelly MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

lemma lin_bound (S : ℕ → ℝ) (μ : ℝ) (h : Tendsto (fun n : ℕ => S n / n) atTop (𝓝 μ))
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |S n - μ * n| ≤ η * n + C := by
  have h1 : ∀ᶠ n : ℕ in atTop, |S n / n - μ| < η := by
    have := (Metric.tendsto_nhds.1 h) η hη
    simpa [Real.dist_eq] using this
  obtain ⟨n₁, hn₁⟩ := (h1.and (eventually_gt_atTop 0)).exists_forall_of_atTop
  refine ⟨∑ n ∈ Finset.range n₁, |S n - μ * n|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun n => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hn : n < n₁
  · have := Finset.single_le_sum (f := fun n => |S n - μ * n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hn)
    have : 0 ≤ η * n := mul_nonneg hη.le hn0
    linarith
  · push Not at hn
    obtain ⟨h2, h3⟩ := hn₁ n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast h3
    have he : S n - μ * n = (S n / n - μ) * n := by field_simp
    rw [he, abs_mul, abs_of_pos hnpos]
    have : 0 ≤ ∑ n ∈ Finset.range n₁, |S n - μ * n| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    nlinarith

lemma tsum_lt_ind (N : ℕ) : (∑' n : ℕ, if n < N then (1:ℝ≥0∞) else 0) = N := by
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by
    simp only [Finset.mem_range] at hn; simp [hn])]
  rw [Finset.sum_ite_of_true (fun n hn => Finset.mem_range.1 hn)]
  simp

lemma renewalCount_le (ξ : ℕ → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (h : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, ξ i) / n) atTop (𝓝 μ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
      renewalCount ξ t ≤ ENNReal.ofReal (2 / μ * t + B) := by
  obtain ⟨C, hC0, hC⟩ := lin_bound _ μ h (μ / 2) (by linarith)
  refine ⟨2 * C / μ + 1, by positivity, fun t ht => ?_⟩
  set N : ℕ := ⌈2 * (t + C) / μ⌉₊
  have hterm : ∀ n : ℕ, (if ∑ i ∈ Finset.range (n + 1), ξ i ≤ t then (1:ℝ≥0∞) else 0) ≤
      if n < N then 1 else 0 := by
    intro n
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      have hb := hC (n + 1)
      rw [abs_le] at hb
      push_cast at hb
      have : ((n:ℝ) + 1) ≤ 2 * (t + C) / μ := by
        rw [le_div_iff₀ hμ]; nlinarith
      have h3 : (n : ℝ) < N := by
        have := Nat.le_ceil (2 * (t + C) / μ); linarith
      exact h2 (by exact_mod_cast h3)
    · exact zero_le
    · exact le_rfl
  unfold renewalCount
  calc (∑' n : ℕ, if ∑ i ∈ Finset.range (n + 1), ξ i ≤ t then (1:ℝ≥0∞) else 0)
      ≤ ∑' n : ℕ, if n < N then (1:ℝ≥0∞) else 0 := ENNReal.tsum_le_tsum hterm
    _ = (N : ℝ≥0∞) := tsum_lt_ind N
    _ ≤ ENNReal.ofReal (2 / μ * t + (2 * C / μ + 1)) := by
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (t + C) / μ by positivity)
      have e : 2 * (t + C) / μ = 2 / μ * t + 2 * C / μ := by field_simp
      linarith

lemma renewalMax_small (ξ : ℕ → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (h : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, ξ i) / n) atTop (𝓝 μ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → renewalMax ξ t ≤ ENNReal.ofReal (δ * t) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := lin_bound _ μ h (μ / 2) (by linarith)
  set η := δ * μ / 8 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨C₂, hC₂0, hC₂⟩ := lin_bound _ μ h η hη
  set D := μ + η * (4 * C₁ / μ + 1) + 2 * C₂ with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨2 * D / δ, by positivity, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  unfold renewalMax
  refine iSup_le fun n => ?_
  split_ifs with hn
  · apply ENNReal.ofReal_le_ofReal
    have hb1 := hC₁ n
    rw [abs_le] at hb1
    have hnle : (n : ℝ) ≤ 2 * (t + C₁) / μ := by
      rw [le_div_iff₀ hμ]; nlinarith
    have hb2 := hC₂ n
    have hb3 := hC₂ (n + 1)
    rw [abs_le] at hb2 hb3
    push_cast at hb3
    have hxi : ξ n = ∑ i ∈ Finset.range (n + 1), ξ i - ∑ i ∈ Finset.range n, ξ i := by
      rw [Finset.sum_range_succ]; ring
    have hξ : ξ n ≤ μ + η * (2 * n + 1) + 2 * C₂ := by nlinarith
    have h4 : η * (2 * n + 1) ≤ η * (4 * (t + C₁) / μ + 1) := by
      apply mul_le_mul_of_nonneg_left _ hη.le
      have : 2 * (n:ℝ) ≤ 4 * (t + C₁) / μ := by
        have e : 4 * (t + C₁) / μ = 2 * (2 * (t + C₁) / μ) := by ring
        rw [e]; linarith
      linarith
    have e2 : η * (4 * (t + C₁) / μ + 1) = δ / 2 * t + η * (4 * C₁ / μ + 1) := by
      rw [hηdef]; field_simp; ring
    have h5 : D ≤ δ / 2 * t := by
      have := (div_le_iff₀ hδ).1 (show 2 * D / δ ≤ t from ht)
      linarith
    nlinarith
  · exact zero_le

end BQ4_DR

namespace BQ4_DR
open BramsonQueueing.FIFOKelly MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

lemma jc_none {K : ℕ} (x : RawState K) (i : ℕ) (h : x.jobs[i]? = none) :
    jobCoordinates x i = (0, 0, 0) := by
  unfold jobCoordinates; rw [h]

lemma jc_some_fst {K : ℕ} (x : RawState K) (i : ℕ) (q : Fin K × ℝ) (h : x.jobs[i]? = some q) :
    (jobCoordinates x i).1 = ((q.1.val + 1 : ℕ) : ℝ) := by
  unfold jobCoordinates; rw [h]

lemma term_nonneg {K : ℕ} (x y : RawState K) (i : ℕ) :
    0 ≤ min 1 (|((jobCoordinates x i).1 - (jobCoordinates y i).1)| +
      |((jobCoordinates x i).2.1 - (jobCoordinates y i).2.1)| +
      |((jobCoordinates x i).2.2 - (jobCoordinates y i).2.2)|) :=
  le_min zero_le_one (by positivity)

lemma one_le_term {K : ℕ} (x y : RawState K) (i : ℕ) (hx : x.jobs[i]? = none)
    (q : Fin K × ℝ) (hy : y.jobs[i]? = some q) :
    1 ≤ min 1 (|((jobCoordinates x i).1 - (jobCoordinates y i).1)| +
      |((jobCoordinates x i).2.1 - (jobCoordinates y i).2.1)| +
      |((jobCoordinates x i).2.2 - (jobCoordinates y i).2.2)|) := by
  rw [jc_none x i hx, jc_some_fst y i q hy]
  have h1 : (1:ℝ) ≤ ((q.1.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have h2 : (1:ℝ) ≤ |(0:ℝ) - ((q.1.val + 1 : ℕ) : ℝ)| := by
    rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; exact h1
  refine le_min le_rfl ?_
  have := abs_nonneg ((0:ℝ) - (jobCoordinates y i).2.1)
  have := abs_nonneg ((0:ℝ) - (jobCoordinates y i).2.2)
  simp only
  linarith

lemma one_le_dist_of_len_ne {K : ℕ} (x y : RawState K)
    (h : x.jobs.length ≠ y.jobs.length) : 1 ≤ stateDistance x y := by
  unfold stateDistance
  have hu : 0 ≤ ∑ k, |x.u k - y.u k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hv : 0 ≤ ∑ k, |x.v k - y.v k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set i := min x.jobs.length y.jobs.length
  have hi : i ∈ Finset.range (max x.jobs.length y.jobs.length) := by
    simp only [Finset.mem_range, i]; omega
  have hterm : 1 ≤ min 1 (|((jobCoordinates x i).1 - (jobCoordinates y i).1)| +
      |((jobCoordinates x i).2.1 - (jobCoordinates y i).2.1)| +
      |((jobCoordinates x i).2.2 - (jobCoordinates y i).2.2)|) := by
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have hi' : i = x.jobs.length := by simp only [i]; omega
      have hx : x.jobs[i]? = none := by rw [List.getElem?_eq_none_iff]; omega
      have hy : y.jobs[i]? = some (y.jobs[i]'(by omega)) := List.getElem?_eq_getElem _
      exact one_le_term x y i hx _ hy
    · have hi' : i = y.jobs.length := by simp only [i]; omega
      have hy : y.jobs[i]? = none := by rw [List.getElem?_eq_none_iff]; omega
      have hx : x.jobs[i]? = some (x.jobs[i]'(by omega)) := List.getElem?_eq_getElem _
      have := one_le_term y x i hy _ hx
      have e : ∀ a b : ℝ, |a - b| = |b - a| := fun a b => abs_sub_comm a b
      rw [e (jobCoordinates y i).1, e (jobCoordinates y i).2.1, e (jobCoordinates y i).2.2] at this
      exact this
  have := Finset.single_le_sum (f := fun i => min 1 (|((jobCoordinates x i).1 - (jobCoordinates y i).1)| +
      |((jobCoordinates x i).2.1 - (jobCoordinates y i).2.1)| +
      |((jobCoordinates x i).2.2 - (jobCoordinates y i).2.2)|)) (fun j _ => term_nonneg x y j) hi
  linarith

lemma abs_size_sub_le {K : ℕ} (x y : RawState K) (h : x.jobs.length = y.jobs.length) :
    |stateSize x - stateSize y| ≤ stateDistance x y := by
  unfold stateSize stateDistance
  have h0 : 0 ≤ ∑ i ∈ Finset.range (max x.jobs.length y.jobs.length),
    min 1 (|((jobCoordinates x i).1 - (jobCoordinates y i).1)| +
      |((jobCoordinates x i).2.1 - (jobCoordinates y i).2.1)| +
      |((jobCoordinates x i).2.2 - (jobCoordinates y i).2.2)|) :=
    Finset.sum_nonneg (fun j _ => term_nonneg x y j)
  have hu : |(∑ k, |x.u k|) - (∑ k, |y.u k|)| ≤ ∑ k, |x.u k - y.u k| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact abs_abs_sub_abs_le_abs_sub _ _
  have hv : |(∑ k, |x.v k|) - (∑ k, |y.v k|)| ≤ ∑ k, |x.v k - y.v k| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact abs_abs_sub_abs_le_abs_sub _ _
  rw [show (x.jobs.length : ℝ) = y.jobs.length by rw [h]]
  have e : (y.jobs.length : ℝ) + ∑ k, |x.u k| + ∑ k, |x.v k| -
      ((y.jobs.length : ℝ) + ∑ k, |y.u k| + ∑ k, |y.v k|) =
      (∑ k, |x.u k| - ∑ k, |y.u k|) + (∑ k, |x.v k| - ∑ k, |y.v k|) := by ring
  rw [e]
  calc _ ≤ |(∑ k, |x.u k|) - (∑ k, |y.u k|)| + |(∑ k, |x.v k|) - (∑ k, |y.v k|)| := abs_add_le _ _
    _ ≤ _ := by linarith

section net
variable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω]

lemma nsize_continuous (N : HLNetwork K J S Ω) : Continuous (nsize N) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨min 1 ε, lt_min one_pos hε, fun a ha => ?_⟩
  rw [N.metric_eq] at ha
  have hl : (N.coordinates a).val.jobs.length = (N.coordinates b).val.jobs.length := by
    by_contra hne
    have := one_le_dist_of_len_ne _ _ hne
    have := min_le_left 1 ε
    linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_size_sub_le _ _ hl) (lt_of_lt_of_le ha (min_le_right _ _))

lemma jobs_continuous (N : HLNetwork K J S Ω) :
    Continuous (fun y : S => ((N.coordinates y).val.jobs.length : ℝ)) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨1, one_pos, fun a ha => ?_⟩
  rw [N.metric_eq] at ha
  have hl : (N.coordinates a).val.jobs.length = (N.coordinates b).val.jobs.length := by
    by_contra hne
    have := one_le_dist_of_len_ne _ _ hne
    linarith
  rw [Real.dist_eq, hl, sub_self, abs_zero]; exact hε

lemma path_measurable (N : HLNetwork K J S Ω) (x : S) (t : ℝ≥0) :
    Measurable (N.process.path x t) :=
  (N.process.adapted x t).mono (N.process.filtration_le x t) le_rfl

lemma transition_measurable (N : HLNetwork K J S Ω) (t : ℝ≥0) :
    Measurable (fun y : S => N.process.transition t y) :=
  Measure.measurable_of_measurable_coe _ fun B hB =>
    (N.process.kernel_measurable B hB).comp (measurable_const.prodMk measurable_id)

lemma ck_le (N : HLNetwork K J S Ω) (x : S) (s t : ℝ≥0) (f : S → ℝ≥0∞) :
    ∫⁻ y, f y ∂(N.process.transition (s + t) x) ≤
      ∫⁻ ω, (∫⁻ y, f y ∂(N.process.transition t (N.process.path x s ω)))
        ∂N.process.probability := by
  have hb : N.process.transition (s + t) x =
      (N.process.transition s x).bind (fun y => N.process.transition t y) := by
    ext B hB
    rw [N.process.semigroup s t x B hB,
      Measure.bind_apply hB (transition_measurable N t).aemeasurable]
  rw [hb]
  refine (Measure.lintegral_bind_le _ _ _).trans ?_
  rw [N.process.transition_law s x]
  exact lintegral_map_le _ _

lemma trans_le (N : HLNetwork K J S Ω) (y : S) (t : ℝ≥0) (f : S → ℝ≥0∞) :
    ∫⁻ z, f z ∂(N.process.transition t y) ≤
      ∫⁻ ω, f (N.process.path y t ω) ∂N.process.probability := by
  rw [N.process.transition_law t y]
  exact lintegral_map_le _ _

end net
end BQ4_DR

namespace BQ4_DR
open BramsonQueueing.FIFOKelly MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

theorem length_eq_sum {K : ℕ} (l : List (Fin K × ℝ)) :
    l.length = ∑ k : Fin K, (l.filter (fun q => q.1 = k)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have : ∀ k : Fin K, ((a :: l).filter (fun q => q.1 = k)).length =
        (if a.1 = k then 1 else 0) + (l.filter (fun q => q.1 = k)).length := by
      intro k
      rw [List.filter_cons]
      split_ifs with h1 h2 h2 <;> simp_all <;> omega
    rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, ← ih,
      Finset.sum_ite_eq]
    simp [Nat.add_comm]

lemma length_eq_sum_qc {K : ℕ} (x : RawState K) :
    (x.jobs.length : ℝ) = ∑ k, (queueCount x k : ℝ) := by
  rw [length_eq_sum x.jobs]; push_cast; rfl

lemma qc_le_length {K : ℕ} (x : RawState K) (k : Fin K) : queueCount x k ≤ x.jobs.length :=
  List.length_filter_le _ _

section net
variable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω]

lemma np_A (N : HLNetwork K J S Ω) (x : S) (ω : Ω) (t : ℝ) (k : Fin K) :
    (networkPaths N x ω).A t k = ((externalAt N x ω t k +
      ∑ l, routingCount N.primitives ω l k (departedAt N x ω t l) : ℕ) : ℝ) := rfl

lemma np_D (N : HLNetwork K J S Ω) (x : S) (ω : Ω) (t : ℝ) (k : Fin K) :
    (networkPaths N x ω).D t k = (departedAt N x ω t k : ℝ) := rfl

lemma np_Z (N : HLNetwork K J S Ω) (x : S) (ω : Ω) (t : ℝ) (k : Fin K) :
    (networkPaths N x ω).Z t k = (queueCount (stateAt N x ω t) k : ℝ) := rfl

lemma np_T0 (N : HLNetwork K J S Ω) (x : S) (ω : Ω) (k : Fin K) :
    (networkPaths N x ω).T 0 k = 0 := by
  show (∫ r in (0:ℝ)..0, _) = 0
  exact intervalIntegral.integral_same

lemma np_W (N : HLNetwork K J S Ω) (x : S) (ω : Ω) (t : ℝ) (j : Fin J) :
    (networkPaths N x ω).W t j = ∑ k, if N.parameters.data.p k = j then
      cumulativeService N.primitives ω (N.coordinates x).val k
        (queueCount (N.coordinates x).val k + (externalAt N x ω t k +
          ∑ l, routingCount N.primitives ω l k (departedAt N x ω t l))) -
        (networkPaths N x ω).T t k else 0 := rfl

lemma stateAt_coe (N : HLNetwork K J S Ω) (x : S) (ω : Ω) (t : ℝ≥0) :
    stateAt N x ω (t : ℝ) = (N.coordinates (N.process.path x t ω)).val := by
  simp [stateAt]

lemma departed_mono (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (k : Fin K)
    {t t' : ℝ} (htt : t ≤ t') : departedAt N x ω t k ≤ departedAt N x ω t' k := by
  have hR := N.dynamics ω hg x
  set e := N.trace x ω with he
  obtain ⟨_, _, _, htend, _, _, hstep, _⟩ := hR
  have hne : ∀ s : ℝ, {n | ENNReal.ofReal s < e.time (n+1)}.Nonempty := by
    intro s
    have hlt : ENNReal.ofReal s < ⊤ := ENNReal.ofReal_lt_top
    have := (htend.eventually (lt_mem_nhds hlt))
    obtain ⟨n, hn⟩ := (this.and (eventually_ge_atTop 1)).exists
    exact ⟨n - 1, by simp only [Set.mem_ofPred_eq]; rw [Nat.sub_add_cancel hn.2]; exact hn.1⟩
  have hidx : eventIndex e t ≤ eventIndex e t' := by
    unfold eventIndex
    apply Nat.sInf_le
    have := Nat.sInf_mem (hne t')
    simp only [Set.mem_ofPred_eq] at this ⊢
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal htt) this
  have hfin : ∀ n, n < eventIndex e t' → e.time (n+1) ≠ ⊤ := by
    intro n hn
    have := Nat.notMem_of_lt_sInf hn
    simp only [Set.mem_ofPred_eq, not_lt] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  have hmono : ∀ d, eventIndex e t + d ≤ eventIndex e t' →
      (e.counters (eventIndex e t)).departed k ≤ (e.counters (eventIndex e t + d)).departed k := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := (hstep (eventIndex e t + d) (hfin _ (by omega))).2
      rw [show eventIndex e t + (d + 1) = eventIndex e t + d + 1 by ring, h2]
      simp only [nextCounters]
      omega
  have := hmono (eventIndex e t' - eventIndex e t) (by omega)
  rw [Nat.add_sub_cancel' hidx] at this
  exact this

lemma cumS_pos (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (k : Fin K) (n : ℕ) (hn : n ≠ 0) :
    0 < cumulativeService N.primitives ω (N.coordinates x).val k n := by
  have hv := (N.coordinates x).property
  obtain ⟨_, _, _, h4, _⟩ := hv
  unfold cumulativeService
  split_ifs with hq
  · exact Finset.sum_pos (fun i _ => hg.2.1 k i) (by simp; omega)
  · have := h4 k
    rw [if_neg hq] at this
    have hs : 0 ≤ ∑ i ∈ Finset.range (n - 1), N.primitives.draw 1 k i ω :=
      Finset.sum_nonneg (fun i _ => (hg.2.1 k i).le)
    linarith [this.1]

lemma cumS_nonneg (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (k : Fin K) (n : ℕ) :
    0 ≤ cumulativeService N.primitives ω (N.coordinates x).val k n := by
  by_cases hn : n = 0
  · subst hn; unfold cumulativeService; split_ifs <;> simp_all
  · exact (cumS_pos N ω hg x k n hn).le

lemma cumS_le (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (k : Fin K) (n : ℕ) :
    cumulativeService N.primitives ω (N.coordinates x).val k n ≤
      |(N.coordinates x).val.v k| + ∑ i ∈ Finset.range n, N.primitives.draw 1 k i ω := by
  have hmono : ∑ i ∈ Finset.range (n - 1), N.primitives.draw 1 k i ω ≤
      ∑ i ∈ Finset.range n, N.primitives.draw 1 k i ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      (fun i _ _ => (hg.2.1 k i).le)
  unfold cumulativeService
  split_ifs with hq hn
  · linarith [abs_nonneg ((N.coordinates x).val.v k)]
  · subst hn; simp
  · linarith [le_abs_self ((N.coordinates x).val.v k)]

lemma external_zero (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (hQN : QNEquations N x ω)
    (k : Fin K) : externalAt N x ω 0 k = 0 := by
  have hq := hQN.2 0 le_rfl k
  by_cases hl : 0 < N.parameters.data.lam k
  · have h1 := (hq.2.1 hl).1
    by_contra hne
    unfold arrivalEpoch at h1
    rw [if_neg hne] at h1
    have hv := (N.coordinates x).property
    obtain ⟨_, _, h3, _, _⟩ := hv
    have hu := h3 k
    rw [if_pos hl] at hu
    have hs : 0 ≤ ∑ i ∈ Finset.range (externalAt N x ω 0 k - 1), N.primitives.draw 0 k i ω :=
      Finset.sum_nonneg (fun i _ => (hg.1 k i hl).le)
    linarith
  · exact hq.2.2.1 hl

lemma departed_zero (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (hQN : QNEquations N x ω)
    (k : Fin K) : departedAt N x ω 0 k = 0 := by
  have hq := (hQN.2 0 le_rfl k).2.2.2.1.1
  rw [np_T0] at hq
  by_contra hne
  have := cumS_pos N ω hg x k _ hne
  linarith

lemma arrivals_zero (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (hQN : QNEquations N x ω)
    (k : Fin K) : externalAt N x ω 0 k +
      ∑ l, routingCount N.primitives ω l k (departedAt N x ω 0 l) = 0 := by
  rw [external_zero N ω hg x hQN k]
  simp [departed_zero N ω hg x hQN, routingCount]

lemma init_departed (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (hQN : QNEquations N x ω)
    (hFF : FIFO N.parameters (networkPaths N x ω)) (k : Fin K)
    (hk : queueCount (N.coordinates x).val k ≠ 0) (s : ℝ)
    (hs : ∑ l, (|(N.coordinates x).val.v l| + ∑ i ∈ Finset.range
        (queueCount (N.coordinates x).val l), N.primitives.draw 1 l i ω) ≤ s) :
    departedAt N x ω s k ≠ 0 := by
  have hF0 := hFF 0 le_rfl k
  rw [np_D, np_Z, np_A, arrivals_zero N ω hg x hQN k, hQN.1] at hF0
  simp only [Nat.cast_zero, add_zero, zero_add] at hF0
  have hW : (networkPaths N x ω).W 0 (N.parameters.data.p k) ≤ s := by
    rw [np_W]
    refine le_trans ?_ hs
    refine Finset.sum_le_sum fun l _ => ?_
    rw [arrivals_zero N ω hg x hQN l, np_T0, add_zero, sub_zero]
    split_ifs
    · exact cumS_le N ω hg x l _
    · exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => (hg.2.1 l i).le)
  have hmono := departed_mono N ω hg x k hW
  intro h0
  rw [h0] at hmono
  have : departedAt N x ω ((networkPaths N x ω).W 0 (N.parameters.data.p k)) k = 0 := by omega
  rw [this] at hF0
  simp at hF0
  exact hk (by exact_mod_cast hF0.symm)

end net
end BQ4_DR

namespace BQ4_DR
open BramsonQueueing.FIFOKelly MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

section net
variable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω]

lemma iid_draw (N : HLNetwork K J S Ω) (a : Fin 3) (k : Fin K) :
    iIndepFun (fun n => N.primitives.draw a k n) N.process.probability :=
  N.primitive_laws.2.2.1.precomp (g := fun n : ℕ => (a, k, n))
    (fun n m h => by simpa using h)

lemma rm0 (N : HLNetwork K J S Ω) (k : Fin K) (hk : 0 < N.parameters.data.lam k) :
    (∀ t : ℝ, Measurable (fun ω => renewalCount (fun i => N.primitives.draw 0 k i ω) t)) ∧
    (∀ t : ℝ, Measurable (fun ω => renewalMax (fun i => N.primitives.draw 0 k i ω) t)) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, renewalCount (fun i => N.primitives.draw 0 k i ω) t ^ 2 ∂N.process.probability ≤
        ENNReal.ofReal (C * (t + 1) ^ 2)) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, renewalMax (fun i => N.primitives.draw 0 k i ω) t ∂N.process.probability ≤
        ENNReal.ofReal (C * (t + 1))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
      ∫⁻ ω, renewalMax (fun i => N.primitives.draw 0 k i ω) t ∂N.process.probability ≤
        ENNReal.ofReal (δ * t)) :=
  haveI := N.process.probability_one
  Renewal.renewal_moments N.process.probability (fun n => N.primitives.draw 0 k n)
    (fun n => N.primitive_laws.2.1 0 k n) (iid_draw N 0 k)
    (fun n => N.primitive_laws.2.2.2.1 0 k n) (N.primitive_laws.2.2.2.2.1 k hk).1
    (N.primitive_laws.2.2.2.2.1 k hk).2.1

lemma rm1 (N : HLNetwork K J S Ω) (k : Fin K) :
    (∀ t : ℝ, Measurable (fun ω => renewalCount (fun i => N.primitives.draw 1 k i ω) t)) ∧
    (∀ t : ℝ, Measurable (fun ω => renewalMax (fun i => N.primitives.draw 1 k i ω) t)) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, renewalCount (fun i => N.primitives.draw 1 k i ω) t ^ 2 ∂N.process.probability ≤
        ENNReal.ofReal (C * (t + 1) ^ 2)) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, renewalMax (fun i => N.primitives.draw 1 k i ω) t ∂N.process.probability ≤
        ENNReal.ofReal (C * (t + 1))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
      ∫⁻ ω, renewalMax (fun i => N.primitives.draw 1 k i ω) t ∂N.process.probability ≤
        ENNReal.ofReal (δ * t)) :=
  haveI := N.process.probability_one
  Renewal.renewal_moments N.process.probability (fun n => N.primitives.draw 1 k n)
    (fun n => N.primitive_laws.2.1 1 k n) (iid_draw N 1 k)
    (fun n => N.primitive_laws.2.2.2.1 1 k n) (N.primitive_laws.2.2.2.2.2.1 k).1
    (N.primitive_laws.2.2.2.2.2.1 k).2.1

lemma stateAt_coe2 (N : HLNetwork K J S Ω) (x : S) (ω : Ω) (t : ℝ≥0) :
    stateAt N x ω (t : ℝ) = (N.coordinates (N.process.path x t ω)).val := by
  simp [stateAt]

lemma nsize_decomp (N : HLNetwork K J S Ω) (y : S) :
    ENNReal.ofReal (nsize N y) = ((N.coordinates y).val.jobs.length : ℝ≥0∞) +
      ∑ k, ENNReal.ofReal |(N.coordinates y).val.u k| +
      ∑ k, ENNReal.ofReal |(N.coordinates y).val.v k| := by
  unfold nsize stateSize
  rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), ENNReal.ofReal_natCast]

lemma jobs_bound (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (hQN : QNEquations N x ω)
    (t : ℝ≥0) :
    ((N.coordinates (N.process.path x t ω)).val.jobs.length : ℝ≥0∞) ≤
      ((N.coordinates x).val.jobs.length : ℝ≥0∞) +
        ∑ k, (if 0 < N.parameters.data.lam k then
          1 + renewalCount (fun i => N.primitives.draw 0 k i ω) t else 0) := by
  have := (Renewal.pathwise_bounds N ω hg x hQN t t.2).1
  rwa [stateAt_coe2] at this

lemma u_bound (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (hQN : QNEquations N x ω)
    (t : ℝ≥0) (k : Fin K) :
    ENNReal.ofReal |(N.coordinates (N.process.path x t ω)).val.u k| ≤
      if 0 < N.parameters.data.lam k then
        ENNReal.ofReal ((N.coordinates x).val.u k - t) +
          renewalMax (fun i => N.primitives.draw 0 k i ω) t else 0 := by
  split_ifs with hl
  · have := (Renewal.pathwise_bounds N ω hg x hQN t t.2).2.1 k
    have e : stateAt N x ω (t : ℝ) = (N.coordinates (N.process.path x t ω)).val := by
      simp [stateAt]
    rwa [e] at this
  · have hv := (N.coordinates (N.process.path x t ω)).property
    obtain ⟨_, _, h3, _, _⟩ := hv
    have := h3 k
    rw [if_neg hl] at this
    simp [this]

lemma v_bound (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (hQN : QNEquations N x ω)
    (t : ℝ≥0) (k : Fin K) :
    ENNReal.ofReal |(N.coordinates (N.process.path x t ω)).val.v k| ≤
      (if departedAt N x ω t k = 0 then ENNReal.ofReal ((N.coordinates x).val.v k) else 0) +
          renewalMax (fun i => N.primitives.draw 1 k i ω) t := by
  have := (Renewal.pathwise_bounds N ω hg x hQN t t.2).2.2 k
  have e : stateAt N x ω (t : ℝ) = (N.coordinates (N.process.path x t ω)).val := by
    simp [stateAt]
  rwa [e] at this

end net
end BQ4_DR

namespace BQ4_DR
open BramsonQueueing.FIFOKelly MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

section net
variable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω]

theorem fluid_jobs (N : HLNetwork K J S Ω)
    (hQ : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω)
    (hA : Associated N (fifoModel N.parameters))
    (Nf : ℝ) (hNf : 0 < Nf)
    (hS : ∀ X, (fifoModel N.parameters).Solution X → ∀ t, 0 ≤ t →
      Nf * (∑ k, X.Z 0 k) ≤ t → X.Z t = 0)
    (Bj c : ℝ) (ω : Ω) (hg : GoodPrimitives N.parameters N.primitives ω)
    (y : ℕ → S) (a : ℕ → ℝ) (t : ℕ → ℝ≥0)
    (ha : ∀ n, 0 < a n) (hat : Tendsto a atTop atTop)
    (hjb : ∀ᶠ n in atTop, ((N.coordinates (y n)).val.jobs.length : ℝ) ≤ Bj * a n)
    (hu : Tendsto (fun n => (∑ k, |(N.coordinates (y n)).val.u k|) / a n) atTop (𝓝 0))
    (hv : Tendsto (fun n => (∑ k, |(N.coordinates (y n)).val.v k|) / a n) atTop (𝓝 0))
    (ht1 : ∀ n, Nf * Bj * a n ≤ t n) (ht2 : ∀ n, (t n : ℝ) ≤ c * a n) :
    Tendsto (fun n => ((N.coordinates (N.process.path (y n) (t n) ω)).val.jobs.length : ℝ)
      / a n) atTop (𝓝 0) := by
  by_contra hcon
  rw [not_tendsto_iff_exists_frequently_notMem] at hcon
  obtain ⟨s, hs, hfr⟩ := hcon
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  have hfr2 := hfr.and_eventually hjb
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hfr2
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hadm : AdmissibleScaling N (a ∘ φ) (y ∘ φ) := by
    refine ⟨fun n => ha _, hat.comp hφt, ⟨Bj, fun n => ?_⟩, hu.comp hφt, hv.comp hφt⟩
    simp only [Function.comp]
    rw [div_le_iff₀ (ha _)]
    exact (hP n).2
  obtain ⟨i, hi, L, hL, hsol⟩ := hA.2.1 ω hg (a ∘ φ) (y ∘ φ) hadm
  have hKpos : (0:ℝ) < (K:ℝ) + 1 := by positivity

  have hZ0 : ∑ k, L.Z 0 k ≤ Bj := by
    refine le_of_forall_pos_lt_add fun η hη => ?_
    obtain ⟨n₀, hn₀⟩ := hL 0 le_rfl (η / ((K:ℝ) + 1)) (by positivity)
    have h1 := hn₀ n₀ le_rfl 0 ⟨le_rfl, le_rfl⟩
    have hb : ∀ k, L.Z 0 k ≤ (queueCount (N.coordinates (y (φ (i n₀)))).val k : ℝ) /
        a (φ (i n₀)) + η / ((K:ℝ) + 1) := by
      intro k
      have := ((h1.1 k).2.2.2)
      simp only [Function.comp, mul_zero] at this
      rw [show (networkPaths N (y (φ (i n₀))) ω).Z 0 k =
        (queueCount (stateAt N (y (φ (i n₀))) ω 0) k : ℝ) from rfl,
        (hQ ω hg _).1] at this
      rw [abs_lt] at this
      linarith
    calc ∑ k, L.Z 0 k ≤ ∑ k, ((queueCount (N.coordinates (y (φ (i n₀)))).val k : ℝ) /
          a (φ (i n₀)) + η / ((K:ℝ) + 1)) := Finset.sum_le_sum fun k _ => hb k
      _ = ((N.coordinates (y (φ (i n₀)))).val.jobs.length : ℝ) / a (φ (i n₀)) +
          (K : ℝ) * (η / ((K:ℝ) + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← length_eq_sum_qc]
          simp
      _ < Bj + η := by
          have h2 := (hP (i n₀)).2
          have h3 : ((N.coordinates (y (φ (i n₀)))).val.jobs.length : ℝ) / a (φ (i n₀)) ≤ Bj := by
            rw [div_le_iff₀ (ha _)]; exact h2
          have h4 : (K : ℝ) * (η / ((K:ℝ) + 1)) < η := by
            rw [mul_div_assoc', div_lt_iff₀ hKpos]; nlinarith
          linarith
  obtain ⟨n₀, hn₀⟩ := hL c (by
      have := ht2 0
      have h0 := ha 0
      by_contra hc; push Not at hc
      have : c * a 0 < 0 := mul_neg_of_neg_of_pos hc h0
      linarith [(t 0).2]) (ε / ((K:ℝ) + 1)) (by positivity)
  set m := φ (i n₀) with hm
  set τ : ℝ := (t m : ℝ) / a m
  have hτ0 : 0 ≤ τ := div_nonneg (t m).2 (ha m).le
  have hτc : τ ≤ c := by rw [div_le_iff₀ (ha m)]; exact ht2 m
  have hτN : Nf * Bj ≤ τ := by rw [le_div_iff₀ (ha m)]; exact ht1 m
  have hLZ : L.Z τ = 0 := hS L hsol τ hτ0 (le_trans
    (mul_le_mul_of_nonneg_left hZ0 hNf.le) hτN)
  have h1 := hn₀ n₀ le_rfl τ ⟨hτ0, hτc⟩
  have hat' : a m * τ = (t m : ℝ) := by
    simp only [τ]; field_simp [(ha m).ne']
  have hb : ∀ k, (queueCount (N.coordinates (N.process.path (y m) (t m) ω)).val k : ℝ) / a m <
      ε / ((K:ℝ) + 1) := by
    intro k
    have := (h1.1 k).2.2.2
    simp only [Function.comp] at this
    rw [← hm, hLZ, hat'] at this
    rw [show (networkPaths N (y m) ω).Z (t m : ℝ) k =
      (queueCount (stateAt N (y m) ω (t m : ℝ)) k : ℝ) from rfl] at this
    simp only [stateAt, Real.toNNReal_coe, Pi.zero_apply, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hsum : ((N.coordinates (N.process.path (y m) (t m) ω)).val.jobs.length : ℝ) / a m < ε := by
    rw [length_eq_sum_qc, Finset.sum_div]
    calc _ ≤ ∑ _k : Fin K, ε / ((K:ℝ) + 1) := Finset.sum_le_sum fun k _ => (hb k).le
      _ = (K:ℝ) * (ε / ((K:ℝ) + 1)) := by simp
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ hKpos]; nlinarith
  have hnot := (hP (i n₀)).1
  apply hnot
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (ha m).le)]
  exact hsum

end net
end BQ4_DR

namespace BQ4_DR
open BramsonQueueing.FIFOKelly MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

lemma tendsto_scaled_M (Mf : ℝ → ℝ≥0∞)
    (hM : ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t → Mf t ≤ ENNReal.ofReal (δ * t))
    (a : ℕ → ℝ) (t : ℕ → ℝ) (c d : ℝ) (hd : 0 < d) (hc : 0 ≤ c)
    (ha : ∀ n, 1 ≤ a n) (hat : Tendsto a atTop atTop)
    (ht1 : ∀ n, d * a n ≤ t n) (ht2 : ∀ n, t n ≤ c * a n) :
    Tendsto (fun n => ENNReal.ofReal (1 / a n) * Mf (t n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun _ => hεt ▸ le_top
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  set δ := ε.toReal / (c + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨T₀, hT₀⟩ := hM δ hδ
  have htt : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono ht1 ?_
    exact Tendsto.const_mul_atTop hd hat
  filter_upwards [htt.eventually_ge_atTop T₀] with n hn
  have ha0 : 0 < a n := lt_of_lt_of_le one_pos (ha n)
  calc ENNReal.ofReal (1 / a n) * Mf (t n) ≤ ENNReal.ofReal (1 / a n) * ENNReal.ofReal (δ * t n) :=
        mul_le_mul_right (hT₀ _ hn) _
    _ = ENNReal.ofReal (δ * (t n / a n)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    _ ≤ ENNReal.ofReal ε.toReal := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : t n / a n ≤ c := by rw [div_le_iff₀ ha0]; exact ht2 n
        calc δ * (t n / a n) ≤ δ * c := mul_le_mul_of_nonneg_left h1 hδ.le
          _ ≤ ε.toReal := by
            simp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    _ = ε := ENNReal.ofReal_toReal hεt

lemma tendsto_ofReal_div (r a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (h : Tendsto (fun n => r n / a n) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (1 / a n) * ENNReal.ofReal (r n)) atTop (𝓝 0) := by
  have := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at this
  refine this.congr fun n => ?_
  rw [← ENNReal.ofReal_mul (by have := ha n; positivity)]
  congr 1; ring

section net
variable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω]

lemma count_sq_const (N : HLNetwork K J S Ω) : ∃ C : Fin K → ℝ, ∀ k,
    0 < N.parameters.data.lam k → ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, renewalCount (fun i => N.primitives.draw 0 k i ω) t ^ 2 ∂N.process.probability ≤
        ENNReal.ofReal (C k * (t + 1) ^ 2) := by
  have : ∀ k, ∃ C : ℝ, 0 < N.parameters.data.lam k → ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, renewalCount (fun i => N.primitives.draw 0 k i ω) t ^ 2 ∂N.process.probability ≤
        ENNReal.ofReal (C * (t + 1) ^ 2) := by
    intro k
    by_cases hk : 0 < N.parameters.data.lam k
    · obtain ⟨C, hC⟩ := (rm0 N k hk).2.2.1
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose C hC using this
  exact ⟨C, hC⟩

lemma scaled_sq_le (N : HLNetwork K J S Ω) (C : ℝ) (k : Fin K)
    (hC : ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, renewalCount (fun i => N.primitives.draw 0 k i ω) t ^ 2 ∂N.process.probability ≤
        ENNReal.ofReal (C * (t + 1) ^ 2))
    (a t c : ℝ) (ha : 1 ≤ a) (ht0 : 0 ≤ t) (ht : t ≤ c * a) :
    ∫⁻ ω, (ENNReal.ofReal (1 / a) *
      renewalCount (fun i => N.primitives.draw 0 k i ω) t) ^ 2 ∂N.process.probability ≤
      ENNReal.ofReal (|C| * (c + 1) ^ 2) := by
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  simp_rw [mul_pow]
  rw [lintegral_const_mul' _ _ (by simp)]
  calc ENNReal.ofReal (1 / a) ^ 2 * ∫⁻ ω, renewalCount (fun i => N.primitives.draw 0 k i ω) t ^ 2
        ∂N.process.probability ≤ ENNReal.ofReal (1 / a) ^ 2 * ENNReal.ofReal (C * (t + 1) ^ 2) :=
        mul_le_mul_right (hC t ht0) _
    _ = ENNReal.ofReal (C * ((t + 1) / a) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : 0 ≤ (t + 1) / a := by positivity
        have h2 : (t + 1) / a ≤ c + 1 := by
          rw [div_le_iff₀ ha0]; nlinarith
        calc C * ((t + 1) / a) ^ 2 ≤ |C| * ((t + 1) / a) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
          _ ≤ |C| * (c + 1) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
              exact pow_le_pow_left₀ h1 h2 2

theorem claimA (N : HLNetwork K J S Ω)
    (hQ : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω)
    (hA : Associated N (fifoModel N.parameters))
    (Nf : ℝ) (hNf : 0 < Nf)
    (hS : ∀ X, (fifoModel N.parameters).Solution X → ∀ t, 0 ≤ t →
      Nf * (∑ k, X.Z 0 k) ≤ t → X.Z t = 0)
    (Bj c : ℝ) (hBj : 0 < Bj) (hc : 0 ≤ c)
    (y : ℕ → S) (a : ℕ → ℝ) (t : ℕ → ℝ≥0)
    (ha : ∀ n, 1 ≤ a n) (hat : Tendsto a atTop atTop)
    (hjb : ∀ᶠ n in atTop, ((N.coordinates (y n)).val.jobs.length : ℝ) ≤ Bj * a n)
    (hu : Tendsto (fun n => (∑ k, |(N.coordinates (y n)).val.u k|) / a n) atTop (𝓝 0))
    (hv : Tendsto (fun n => (∑ k, |(N.coordinates (y n)).val.v k|) / a n) atTop (𝓝 0))
    (ht1 : ∀ n, Nf * Bj * a n ≤ t n) (ht2 : ∀ n, (t n : ℝ) ≤ c * a n) :
    Tendsto (fun n => ENNReal.ofReal (1 / a n) *
      ∫⁻ z, ENNReal.ofReal (nsize N z) ∂(N.process.transition (t n) (y n))) atTop (𝓝 0) := by
  have := N.process.probability_one
  set μ := N.process.probability with hμ
  set U := N.primitives
  have ha0 : ∀ n, 0 < a n := fun n => lt_of_lt_of_le one_pos (ha n)
  set ι : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / a n) with hι
  have hι1 : ∀ n, ι n ≤ 1 := fun n => by
    rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    rw [div_le_one (ha0 n)]; exact ha n
  have hιt : ∀ n, ι n ≠ ⊤ := fun n => ENNReal.ofReal_ne_top
  have hgood := Renewal.good_primitives_ae N

  set Jf : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal ((N.coordinates (N.process.path (y n) (t n) ω)).val.jobs.length : ℝ)
  set Xf : ℕ → Fin K → Ω → ℝ≥0∞ := fun n k ω => if 0 < N.parameters.data.lam k then
    ENNReal.ofReal |(N.coordinates (y n)).val.u k| + renewalMax (fun i => U.draw 0 k i ω) (t n)
    else 0
  set Yf : ℕ → Fin K → Ω → ℝ≥0∞ := fun n k ω =>
    ENNReal.ofReal |(N.coordinates (y n)).val.v k| + renewalMax (fun i => U.draw 1 k i ω) (t n)
  have hJm : ∀ n, Measurable (Jf n) := fun n =>
    ENNReal.measurable_ofReal.comp ((jobs_continuous N).measurable.comp (path_measurable N _ _))
  have hXm : ∀ n k, Measurable (Xf n k) := by
    intro n k
    by_cases hk : 0 < N.parameters.data.lam k
    · simp only [Xf, if_pos hk]
      exact measurable_const.add ((rm0 N k hk).2.1 _)
    · simp only [Xf, if_neg hk]; exact measurable_const
  have hYm : ∀ n k, Measurable (Yf n k) := fun n k =>
    measurable_const.add ((rm1 N k).2.1 _)

  have hpt : ∀ n, ∀ᵐ ω ∂μ, ENNReal.ofReal (nsize N (N.process.path (y n) (t n) ω)) ≤
      Jf n ω + ∑ k, Xf n k ω + ∑ k, Yf n k ω := by
    intro n
    filter_upwards [hgood] with ω hg
    have hQN := hQ ω hg (y n)
    rw [nsize_decomp]
    simp only [Jf, ENNReal.ofReal_natCast]
    gcongr with k hk k hk
    · refine (u_bound N ω hg (y n) hQN (t n) k).trans ?_
      simp only [Xf]
      split_ifs
      · gcongr
        have := (t n).2
        have := le_abs_self ((N.coordinates (y n)).val.u k)
        linarith
      · exact le_rfl
    · refine (v_bound N ω hg (y n) hQN (t n) k).trans ?_
      simp only [Yf]
      gcongr
      split_ifs
      · exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      · exact zero_le
  have hbound : ∀ n, ι n * ∫⁻ z, ENNReal.ofReal (nsize N z) ∂(N.process.transition (t n) (y n)) ≤
      ∫⁻ ω, ι n * Jf n ω ∂μ + ∑ k, ι n * ∫⁻ ω, Xf n k ω ∂μ + ∑ k, ι n * ∫⁻ ω, Yf n k ω ∂μ := by
    intro n
    calc _ ≤ ι n * ∫⁻ ω, (Jf n ω + ∑ k, Xf n k ω + ∑ k, Yf n k ω) ∂μ := by
          gcongr
          exact (trans_le N (y n) (t n) _).trans (lintegral_mono_ae (hpt n))
      _ = _ := by
          have e1 : ∫⁻ ω, (Jf n ω + ∑ k, Xf n k ω + ∑ k, Yf n k ω) ∂μ =
              ∫⁻ ω, (Jf n ω + ∑ k, Xf n k ω) ∂μ + ∫⁻ ω, ∑ k, Yf n k ω ∂μ :=
            lintegral_add_right _ (Finset.measurable_fun_sum _ fun k _ => hYm n k)
          have e2 : ∫⁻ ω, (Jf n ω + ∑ k, Xf n k ω) ∂μ =
              ∫⁻ ω, Jf n ω ∂μ + ∫⁻ ω, ∑ k, Xf n k ω ∂μ :=
            lintegral_add_right _ (Finset.measurable_fun_sum _ fun k _ => hXm n k)
          rw [e1, e2, lintegral_finsetSum _ fun k _ => hXm n k,
            lintegral_finsetSum _ fun k _ => hYm n k, lintegral_const_mul' _ _ (hιt n),
            mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]

  have hJ : Tendsto (fun n => ∫⁻ ω, ι n * Jf n ω ∂μ) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := count_sq_const N
    refine ui_lemma μ (fun n ω => ι n * Jf n ω)
      (fun n k ω => if 0 < N.parameters.data.lam k then
        ι n * renewalCount (fun i => U.draw 0 k i ω) (t n) else 0) (fun _ _ => 0)
      (ENNReal.ofReal Bj + K) (by simp) (ENNReal.ofReal (∑ k, |C k| * (c + 1) ^ 2)) (by simp)
      (fun n => ((hJm n).const_mul _).aemeasurable) ?_ ?_ ?_ ?_ (by simp)
    · intro n k
      by_cases hk : 0 < N.parameters.data.lam k
      · simp only [if_pos hk]; exact (((rm0 N k hk).1 _).const_mul _).aemeasurable
      · simp only [if_neg hk]; exact aemeasurable_const
    · filter_upwards [hgood] with ω hg
      have := fluid_jobs N hQ hA Nf hNf hS Bj c ω hg y a t ha0 hat hjb hu hv ht1 ht2
      exact tendsto_ofReal_div _ a ha0 this
    · filter_upwards [hjb] with n hn
      filter_upwards [hgood] with ω hg
      have hjb' := jobs_bound N ω hg (y n) (hQ ω hg (y n)) (t n)
      simp only [Jf, ENNReal.ofReal_natCast, add_zero]
      calc ι n * ((N.coordinates (N.process.path (y n) (t n) ω)).val.jobs.length : ℝ≥0∞)
          ≤ ι n * (((N.coordinates (y n)).val.jobs.length : ℝ≥0∞) +
            ∑ k, (if 0 < N.parameters.data.lam k then
              1 + renewalCount (fun i => U.draw 0 k i ω) (t n) else 0)) := by gcongr
        _ = ι n * ((N.coordinates (y n)).val.jobs.length : ℝ≥0∞) +
            ∑ k, ι n * (if 0 < N.parameters.data.lam k then
              1 + renewalCount (fun i => U.draw 0 k i ω) (t n) else 0) := by
            rw [mul_add, Finset.mul_sum]
        _ ≤ ENNReal.ofReal Bj + ∑ k : Fin K, (1 + if 0 < N.parameters.data.lam k then
              ι n * renewalCount (fun i => U.draw 0 k i ω) (t n) else 0) := by
            gcongr with k hk
            · rw [← ENNReal.ofReal_natCast, hι, ← ENNReal.ofReal_mul (by have := ha0 n; positivity)]
              apply ENNReal.ofReal_le_ofReal
              rw [one_div_mul_eq_div, div_le_iff₀ (ha0 n)]; exact hn
            · split_ifs
              · rw [mul_add, mul_one]; gcongr; exact hι1 n
              · simp
        _ = _ := by
            rw [Finset.sum_add_distrib]; simp [add_assoc]
    · refine Eventually.of_forall fun n k => ?_
      by_cases hk : 0 < N.parameters.data.lam k
      · simp only [if_pos hk]
        refine (scaled_sq_le N (C k) k (hC k hk) (a n) (t n) c (ha n) (t n).2 (ht2 n)).trans ?_
        apply ENNReal.ofReal_le_ofReal
        exact Finset.single_le_sum (f := fun k => |C k| * (c + 1) ^ 2)
          (fun k _ => by positivity) (Finset.mem_univ k)
      · simp only [if_neg hk]; simp
  have hd : 0 < Nf * Bj := mul_pos hNf hBj
  have hX : ∀ k, Tendsto (fun n => ι n * ∫⁻ ω, Xf n k ω ∂μ) atTop (𝓝 0) := by
    intro k
    by_cases hk : 0 < N.parameters.data.lam k
    · simp only [Xf, if_pos hk]
      have e : ∀ n, ι n * ∫⁻ ω, (ENNReal.ofReal |(N.coordinates (y n)).val.u k| +
          renewalMax (fun i => U.draw 0 k i ω) (t n)) ∂μ =
          ι n * ENNReal.ofReal |(N.coordinates (y n)).val.u k| +
          ι n * ∫⁻ ω, renewalMax (fun i => U.draw 0 k i ω) (t n) ∂μ := by
        intro n
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, mul_add]
      simp_rw [e]
      rw [← add_zero (0 : ℝ≥0∞)]
      refine Tendsto.add ?_ ?_
      · refine tendsto_ofReal_div _ a ha0 ?_
        refine squeeze_zero (fun n => div_nonneg (abs_nonneg _) (ha0 n).le) (fun n => ?_) hu
        gcongr
        · exact (ha0 n).le
        · exact Finset.single_le_sum (f := fun k => |(N.coordinates (y n)).val.u k|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      · exact tendsto_scaled_M _ (rm0 N k hk).2.2.2.2 a (fun n => t n) c (Nf * Bj) hd hc ha hat
          (fun n => by have := ht1 n; linarith) ht2
    · simp only [Xf, if_neg hk, lintegral_zero, mul_zero]; exact tendsto_const_nhds
  have hY : ∀ k, Tendsto (fun n => ι n * ∫⁻ ω, Yf n k ω ∂μ) atTop (𝓝 0) := by
    intro k
    have e : ∀ n, ι n * ∫⁻ ω, Yf n k ω ∂μ =
        ι n * ENNReal.ofReal |(N.coordinates (y n)).val.v k| +
        ι n * ∫⁻ ω, renewalMax (fun i => U.draw 1 k i ω) (t n) ∂μ := by
      intro n
      simp only [Yf]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, mul_add]
    simp_rw [e]
    rw [← add_zero (0 : ℝ≥0∞)]
    refine Tendsto.add ?_ ?_
    · refine tendsto_ofReal_div _ a ha0 ?_
      refine squeeze_zero (fun n => div_nonneg (abs_nonneg _) (ha0 n).le) (fun n => ?_) hv
      gcongr
      · exact (ha0 n).le
      · exact Finset.single_le_sum (f := fun k => |(N.coordinates (y n)).val.v k|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    · exact tendsto_scaled_M _ (rm1 N k).2.2.2.2 a (fun n => t n) c (Nf * Bj) hd hc ha hat
        (fun n => by have := ht1 n; linarith) ht2
  have hsum : Tendsto (fun n => ∫⁻ ω, ι n * Jf n ω ∂μ + ∑ k, ι n * ∫⁻ ω, Xf n k ω ∂μ +
      ∑ k, ι n * ∫⁻ ω, Yf n k ω ∂μ) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin K)) (fun k _ => hX k)
    have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin K)) (fun k _ => hY k)
    simp only [Finset.sum_const_zero] at h1 h2
    simpa using (hJ.add h1).add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le)
    hbound

end net

end BQ4_DR

namespace BQ4_DR
open BramsonQueueing.FIFOKelly MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

lemma tendsto_zero_of_le (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ ε) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := (h (ε / 2) (by positivity)).exists_forall_of_atTop
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
  have := hn₀ n hn; linarith

section net
variable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω]

noncomputable def c1N (N : HLNetwork K J S Ω) : ℝ := 2 + ∑ k, (N.parameters.data.m k + 1)

noncomputable def BjN (N : HLNetwork K J S Ω) : ℝ :=
  2 + K + 2 * c1N N * ∑ k, N.parameters.data.lam k

lemma c1N_ge (N : HLNetwork K J S Ω) : 2 ≤ c1N N := by
  unfold c1N
  have : 0 ≤ ∑ k, (N.parameters.data.m k + 1) :=
    Finset.sum_nonneg fun k _ => by linarith [N.parameters.data.m_pos k]
  linarith

lemma BjN_pos (N : HLNetwork K J S Ω) : 0 < BjN N := by
  unfold BjN
  have : 0 ≤ ∑ k, N.parameters.data.lam k := Finset.sum_nonneg fun k _ => N.parameters.data.lam_nonneg k
  have := c1N_ge N
  positivity

lemma parts_le (x : RawState K) :
    (x.jobs.length : ℝ) ≤ stateSize x ∧ ∑ k, |x.u k| ≤ stateSize x ∧ ∑ k, |x.v k| ≤ stateSize x := by
  unfold stateSize
  have h1 : 0 ≤ ∑ k, |x.u k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ k, |x.v k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 : (0:ℝ) ≤ x.jobs.length := Nat.cast_nonneg _
  refine ⟨by linarith, by linarith, by linarith⟩

theorem claimB (N : HLNetwork K J S Ω)
    (hQ : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω)
    (hF : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S,
      FIFO N.parameters (networkPaths N x ω))
    (ω : Ω) (hg : GoodPrimitives N.parameters N.primitives ω)
    (x : ℕ → S) (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) (hat : Tendsto a atTop atTop)
    (hxa : ∀ n, nsize N (x n) ≤ a n) :
    (∀ᶠ n in atTop, ((N.coordinates (N.process.path (x n) (Real.toNNReal (c1N N * a n)) ω)).val.jobs.length : ℝ) ≤ BjN N * a n) ∧
    Tendsto (fun n => (∑ k, |(N.coordinates (N.process.path (x n) (Real.toNNReal (c1N N * a n)) ω)).val.u k|) / a n) atTop (𝓝 0) ∧
    Tendsto (fun n => (∑ k, |(N.coordinates (N.process.path (x n) (Real.toNNReal (c1N N * a n)) ω)).val.v k|) / a n) atTop (𝓝 0) := by
  set c1 := c1N N with hc1def
  have hc1 : 2 ≤ c1 := c1N_ge N
  have ha0 : ∀ n, 0 < a n := fun n => lt_of_lt_of_le one_pos (ha n)
  set s : ℕ → ℝ≥0 := fun n => Real.toNNReal (c1 * a n) with hsdef
  have hs : ∀ n, (s n : ℝ) = c1 * a n := fun n =>
    Real.coe_toNNReal _ (by have := ha0 n; positivity)
  have hst : Tendsto (fun n => (s n : ℝ)) atTop atTop := by
    simp_rw [hs]; exact Tendsto.const_mul_atTop (by linarith) hat
  have hparts := fun n => parts_le (N.coordinates (x n)).val
  set U := N.primitives
  set y : ℕ → S := fun n => N.process.path (x n) (s n) ω with hydef
  refine ⟨?_, ?_, ?_⟩
  · 
    have hB : ∀ k, ∃ B : ℝ, 0 ≤ B ∧ (0 < N.parameters.data.lam k → ∀ t : ℝ, 0 ≤ t →
        renewalCount (fun i => U.draw 0 k i ω) t ≤
          ENNReal.ofReal (2 * N.parameters.data.lam k * t + B)) := by
      intro k
      by_cases hk : 0 < N.parameters.data.lam k
      · obtain ⟨B, hB0, hB⟩ := renewalCount_le (fun i => U.draw 0 k i ω) _ (inv_pos.2 hk)
          (hg.2.2.2.1 k hk)
        refine ⟨B, hB0, fun _ t ht => ?_⟩
        have := hB t ht
        rwa [div_inv_eq_mul] at this
      · exact ⟨0, le_rfl, fun h => absurd h hk⟩
    choose B hB0 hB using hB
    filter_upwards [hat.eventually_ge_atTop (∑ k, B k)] with n hn
    have hj := jobs_bound N ω hg (x n) (hQ ω hg (x n)) (s n)
    have hterm : ∀ k, (if 0 < N.parameters.data.lam k then
        1 + renewalCount (fun i => U.draw 0 k i ω) (s n) else 0) ≤
        ENNReal.ofReal (1 + (2 * N.parameters.data.lam k * (s n) + B k)) := by
      intro k
      split_ifs with hk
      · rw [ENNReal.ofReal_add zero_le_one (by
            have := N.parameters.data.lam_nonneg k; have := hB0 k; positivity), ENNReal.ofReal_one]
        gcongr
        exact hB k hk _ (s n).2
      · exact zero_le
    have h2 : ((N.coordinates (y n)).val.jobs.length : ℝ≥0∞) ≤
        ENNReal.ofReal ((N.coordinates (x n)).val.jobs.length +
          ∑ k, (1 + (2 * N.parameters.data.lam k * (s n) + B k))) := by
      refine hj.trans ?_
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => by
          have := N.parameters.data.lam_nonneg k; have := hB0 k; positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun k _ => by
          have := N.parameters.data.lam_nonneg k; have := hB0 k; positivity)]
      gcongr with k
      exact hterm k
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by
        have := Finset.sum_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => (by
          have := N.parameters.data.lam_nonneg k; have := hB0 k
          exact (by positivity : (0:ℝ) ≤ 1 + (2 * N.parameters.data.lam k * (s n) + B k)))
        positivity)] at h2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs n] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    have hjx : ((N.coordinates (x n)).val.jobs.length : ℝ) ≤ a n := (hparts n).1.trans (hxa n)
    have e : ∑ k, 2 * N.parameters.data.lam k * (c1 * a n) =
        2 * c1 * (∑ k, N.parameters.data.lam k) * a n := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [e] at h2
    unfold BjN
    rw [← hc1def]
    have hK : (K : ℝ) ≤ K * a n := by
      have := ha n; nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
    nlinarith
  · 
    apply tendsto_zero_of_le _ (fun n => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (ha0 n).le)
    intro ε hε
    set δ := ε / ((K : ℝ) * c1 + 1)
    have hδ : 0 < δ := by positivity
    have hk : ∀ k, ∀ᶠ n in atTop, |(N.coordinates (y n)).val.u k| ≤ δ * (s n) := by
      intro k
      by_cases hl : 0 < N.parameters.data.lam k
      · obtain ⟨T, _, hT⟩ := renewalMax_small (fun i => U.draw 0 k i ω) _ (inv_pos.2 hl)
          (hg.2.2.2.1 k hl) δ hδ
        filter_upwards [hst.eventually_ge_atTop T] with n hn
        have hb := u_bound N ω hg (x n) (hQ ω hg (x n)) (s n) k
        rw [if_pos hl] at hb
        have hu0 : (N.coordinates (x n)).val.u k - (s n) ≤ 0 := by
          have h1 : |(N.coordinates (x n)).val.u k| ≤ ∑ k, |(N.coordinates (x n)).val.u k| :=
            Finset.single_le_sum (f := fun k => |(N.coordinates (x n)).val.u k|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
          have h2 := (hparts n).2.1
          have h3 : stateSize (N.coordinates (x n)).val ≤ a n := hxa n
          have h4 := le_abs_self ((N.coordinates (x n)).val.u k)
          rw [hs n]
          have := ha n
          nlinarith
        rw [ENNReal.ofReal_of_nonpos hu0, zero_add] at hb
        have := hb.trans (hT _ hn)
        exact (ENNReal.ofReal_le_ofReal_iff (by have := (s n).2; positivity)).1 this
      · refine Eventually.of_forall fun n => ?_
        have hv := (N.coordinates (y n)).property
        obtain ⟨_, _, h3, _, _⟩ := hv
        have := h3 k
        rw [if_neg hl] at this
        rw [this, abs_zero]; have := (s n).2; positivity
    filter_upwards [eventually_all.2 hk] with n hn
    rw [div_le_iff₀ (ha0 n)]
    calc ∑ k, |(N.coordinates (y n)).val.u k| ≤ ∑ _k : Fin K, δ * (s n) :=
          Finset.sum_le_sum fun k _ => hn k
      _ = (K : ℝ) * δ * c1 * a n := by rw [Finset.sum_const, hs n]; simp; ring
      _ ≤ ε * a n := by
          apply mul_le_mul_of_nonneg_right _ (ha0 n).le
          simp only [δ]
          rw [mul_assoc, mul_comm δ, ← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
          have : 0 ≤ (K : ℝ) * c1 := by positivity
          nlinarith
  · 
    apply tendsto_zero_of_le _ (fun n => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (ha0 n).le)
    intro ε hε
    set δ := ε / ((K : ℝ) * c1 + 1)
    have hδ : 0 < δ := by positivity
    have hC : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∑ i ∈ Finset.range q, U.draw 1 l i ω ≤
        (N.parameters.data.m l + 1) * q + C := by
      intro l
      obtain ⟨C, hC0, hC⟩ := lin_bound _ _ (hg.2.2.2.2.1 l) 1 one_pos
      refine ⟨C, hC0, fun q => ?_⟩
      have := hC q
      rw [abs_le] at this
      linarith
    choose C hC0 hC using hC
    have hite : ∀ᶠ n in atTop, ∀ k, (if departedAt N (x n) ω (s n) k = 0 then
        ENNReal.ofReal ((N.coordinates (x n)).val.v k) else 0) = 0 := by
      filter_upwards [hat.eventually_ge_atTop (∑ l, C l)] with n hn k
      by_cases hq : queueCount (N.coordinates (x n)).val k = 0
      · have hv := (N.coordinates (x n)).property
        obtain ⟨_, _, _, h4, _⟩ := hv
        have := h4 k
        rw [if_pos hq] at this
        rw [this.1]; simp
      · have hdep := init_departed N ω hg (x n) (hQ ω hg (x n)) (hF ω hg (x n)) k hq (s n) (by
          have hjx : ((N.coordinates (x n)).val.jobs.length : ℝ) ≤ a n :=
            (hparts n).1.trans (hxa n)
          calc ∑ l, (|(N.coordinates (x n)).val.v l| + ∑ i ∈ Finset.range
                (queueCount (N.coordinates (x n)).val l), U.draw 1 l i ω)
              ≤ ∑ l, (|(N.coordinates (x n)).val.v l| + ((N.parameters.data.m l + 1) * a n + C l)) := by
                gcongr with l
                refine (hC l _).trans ?_
                gcongr
                · linarith [N.parameters.data.m_pos l]
                · exact le_trans (by exact_mod_cast qc_le_length _ l) hjx
            _ = (∑ l, |(N.coordinates (x n)).val.v l|) + (∑ l, (N.parameters.data.m l + 1)) * a n
                + ∑ l, C l := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul]; ring
            _ ≤ (s n : ℝ) := by
                rw [hs n, hc1def]; unfold c1N
                have := (hparts n).2.2.trans (hxa n)
                nlinarith [ha n])
        rw [if_neg hdep]
    have hk : ∀ k, ∀ᶠ n in atTop, |(N.coordinates (y n)).val.v k| ≤ δ * (s n) := by
      intro k
      obtain ⟨T, _, hT⟩ := renewalMax_small (fun i => U.draw 1 k i ω) _
        (N.parameters.data.m_pos k) (hg.2.2.2.2.1 k) δ hδ
      filter_upwards [hst.eventually_ge_atTop T, hite] with n hn hn2
      have hb := v_bound N ω hg (x n) (hQ ω hg (x n)) (s n) k
      rw [hn2 k, zero_add] at hb
      have := hb.trans (hT _ hn)
      exact (ENNReal.ofReal_le_ofReal_iff (by have := (s n).2; positivity)).1 this
    filter_upwards [eventually_all.2 hk] with n hn
    rw [div_le_iff₀ (ha0 n)]
    calc ∑ k, |(N.coordinates (y n)).val.v k| ≤ ∑ _k : Fin K, δ * (s n) :=
          Finset.sum_le_sum fun k _ => hn k
      _ = (K : ℝ) * δ * c1 * a n := by rw [Finset.sum_const, hs n]; simp; ring
      _ ≤ ε * a n := by
          apply mul_le_mul_of_nonneg_right _ (ha0 n).le
          simp only [δ]
          rw [mul_assoc, mul_comm δ, ← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
          have : 0 ≤ (K : ℝ) * c1 := by positivity
          nlinarith

end net
end BQ4_DR

namespace BQ4_DR
open BramsonQueueing.FIFOKelly MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

section net
variable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω]

lemma size_le_restart (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (hQN : QNEquations N x ω)
    (t : ℝ≥0) :
    ENNReal.ofReal (nsize N (N.process.path x t ω)) ≤ ENNReal.ofReal (nsize N x) + K +
      ∑ k, (if 0 < N.parameters.data.lam k then
        renewalCount (fun i => N.primitives.draw 0 k i ω) t else 0) +
      (∑ k, (if 0 < N.parameters.data.lam k then
        renewalMax (fun i => N.primitives.draw 0 k i ω) t else 0) +
      ∑ k, renewalMax (fun i => N.primitives.draw 1 k i ω) t) := by
  rw [nsize_decomp, nsize_decomp]
  have hj := jobs_bound N ω hg x hQN t
  have hj2 : ∑ k, (if 0 < N.parameters.data.lam k then
      1 + renewalCount (fun i => N.primitives.draw 0 k i ω) t else 0) ≤
      (K : ℝ≥0∞) + ∑ k, (if 0 < N.parameters.data.lam k then
        renewalCount (fun i => N.primitives.draw 0 k i ω) t else 0) := by
    calc _ ≤ ∑ k : Fin K, (1 + if 0 < N.parameters.data.lam k then
          renewalCount (fun i => N.primitives.draw 0 k i ω) t else 0) := by
          gcongr with k
          split_ifs <;> simp
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hu : ∑ k, ENNReal.ofReal |(N.coordinates (N.process.path x t ω)).val.u k| ≤
      ∑ k, ENNReal.ofReal |(N.coordinates x).val.u k| + ∑ k, (if 0 < N.parameters.data.lam k then
        renewalMax (fun i => N.primitives.draw 0 k i ω) t else 0) := by
    rw [← Finset.sum_add_distrib]
    gcongr with k
    refine (u_bound N ω hg x hQN t k).trans ?_
    split_ifs
    · gcongr
      have := t.2
      have := le_abs_self ((N.coordinates x).val.u k)
      linarith
    · simp
  have hv : ∑ k, ENNReal.ofReal |(N.coordinates (N.process.path x t ω)).val.v k| ≤
      ∑ k, ENNReal.ofReal |(N.coordinates x).val.v k| +
        ∑ k, renewalMax (fun i => N.primitives.draw 1 k i ω) t := by
    rw [← Finset.sum_add_distrib]
    gcongr with k
    refine (v_bound N ω hg x hQN t k).trans ?_
    gcongr
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    · exact zero_le
  calc _ ≤ ((N.coordinates x).val.jobs.length : ℝ≥0∞) + ((K : ℝ≥0∞) + ∑ k,
        (if 0 < N.parameters.data.lam k then
          renewalCount (fun i => N.primitives.draw 0 k i ω) t else 0)) +
        (∑ k, ENNReal.ofReal |(N.coordinates x).val.u k| + ∑ k,
          (if 0 < N.parameters.data.lam k then
          renewalMax (fun i => N.primitives.draw 0 k i ω) t else 0)) +
        (∑ k, ENNReal.ofReal |(N.coordinates x).val.v k| +
        ∑ k, renewalMax (fun i => N.primitives.draw 1 k i ω) t) := by
        gcongr
        exact hj.trans (by gcongr)
    _ = _ := by ring

theorem outer (N : HLNetwork K J S Ω)
    (hQ : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω)
    (hF : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S,
      FIFO N.parameters (networkPaths N x ω))
    (hA : Associated N (fifoModel N.parameters))
    (Nf : ℝ) (hNf : 0 < Nf)
    (hS : ∀ X, (fifoModel N.parameters).Solution X → ∀ t, 0 ≤ t →
      Nf * (∑ k, X.Z 0 k) ≤ t → X.Z t = 0)
    (x : ℕ → S) (a : ℕ → ℝ) (t : ℕ → ℝ≥0)
    (ha : ∀ n, 1 ≤ a n) (hat : Tendsto a atTop atTop) (hxa : ∀ n, nsize N (x n) ≤ a n)
    (ht1 : ∀ n, (c1N N + Nf * BjN N + 1) * a n ≤ t n)
    (ht2 : ∀ n, (t n : ℝ) ≤ 2 * (c1N N + Nf * BjN N + 1) * a n) :
    Tendsto (fun n => ENNReal.ofReal (1 / a n) *
      ∫⁻ z, ENNReal.ofReal (nsize N z) ∂(N.process.transition (t n) (x n))) atTop (𝓝 0) := by
  have := N.process.probability_one
  set μ := N.process.probability with hμ
  set U := N.primitives
  set c1 := c1N N with hc1def
  set Bj := BjN N with hBjdef
  set c := c1N N + Nf * BjN N + 1 with hcdef
  have hc1 : 2 ≤ c1 := c1N_ge N
  have hBj : 0 < Bj := BjN_pos N
  have hc : 0 < c := by positivity
  have ha0 : ∀ n, 0 < a n := fun n => lt_of_lt_of_le one_pos (ha n)
  set s : ℕ → ℝ≥0 := fun n => Real.toNNReal (c1 * a n) with hsdef
  have hs : ∀ n, (s n : ℝ) = c1 * a n := fun n =>
    Real.coe_toNNReal _ (by have := ha0 n; positivity)
  have hsle : ∀ n, s n ≤ t n := by
    intro n; rw [← NNReal.coe_le_coe, hs n]
    refine le_trans ?_ (ht1 n)
    apply mul_le_mul_of_nonneg_right _ (ha0 n).le
    have : 0 ≤ Nf * Bj := by positivity
    linarith
  set t' : ℕ → ℝ≥0 := fun n => t n - s n with ht'def
  have ht' : ∀ n, (t' n : ℝ) = t n - c1 * a n := fun n => by
    simp only [t']; rw [NNReal.coe_sub (hsle n), hs n]
  have htsum : ∀ n, t n = s n + t' n := fun n => (add_tsub_cancel_of_le (hsle n)).symm
  set ι : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / a n) with hι
  have hι1 : ∀ n, ι n ≤ 1 := fun n => by
    rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    rw [div_le_one (ha0 n)]; exact ha n
  have hιt : ∀ n, ι n ≠ ⊤ := fun n => ENNReal.ofReal_ne_top
  have hgood := Renewal.good_primitives_ae N
  set g : ℕ → S → ℝ≥0∞ := fun n y =>
    ∫⁻ z, ENNReal.ofReal (nsize N z) ∂(N.process.transition (t' n) y) with hgdef
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
      (nsize_continuous N).measurable)).comp (transition_measurable N (t' n))
  set f : ℕ → Ω → ℝ≥0∞ := fun n ω => ι n * g n (N.process.path (x n) (s n) ω) with hfdef
  have hfm : ∀ n, Measurable (f n) := fun n =>
    ((hgm n).comp (path_measurable N _ _)).const_mul _
  have hbound : ∀ n, ι n * ∫⁻ z, ENNReal.ofReal (nsize N z) ∂(N.process.transition (t n) (x n))
      ≤ ∫⁻ ω, f n ω ∂μ := by
    intro n
    simp only [f]
    rw [lintegral_const_mul' _ _ (hιt n), htsum n]
    gcongr
    exact ck_le N (x n) (s n) (t' n) _
  obtain ⟨b', hb'0, hb'⟩ := Renewal.network_moment N hQ
  obtain ⟨C, hC⟩ := count_sq_const N
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le) hbound
  refine ui_lemma μ f
    (fun n k ω => if 0 < N.parameters.data.lam k then
      ι n * renewalCount (fun i => U.draw 0 k i ω) (s n) else 0)
    (fun n ω => ι n * (∑ k, (if 0 < N.parameters.data.lam k then
        renewalMax (fun i => U.draw 0 k i ω) (s n) else 0) +
      ∑ k, renewalMax (fun i => U.draw 1 k i ω) (s n)))
    (1 + K + ENNReal.ofReal (b' * (2 * c + 1))) (by simp)
    (ENNReal.ofReal (∑ k, |C k| * (c1 + 1) ^ 2)) (by simp)
    (fun n => (hfm n).aemeasurable) ?_ ?_ ?_ ?_ ?_
  · intro n k
    by_cases hk : 0 < N.parameters.data.lam k
    · simp only [if_pos hk]; exact (((rm0 N k hk).1 _).const_mul _).aemeasurable
    · simp only [if_neg hk]; exact aemeasurable_const
  · 
    filter_upwards [hgood] with ω hg
    obtain ⟨hjb, hu, hv⟩ := claimB N hQ hF ω hg x a ha hat hxa
    exact claimA N hQ hA Nf hNf hS Bj (2 * c) hBj (by positivity)
      (fun n => N.process.path (x n) (s n) ω) a t' ha hat hjb hu hv
      (fun n => by
        rw [ht' n]; have := ht1 n
        have : Nf * Bj * a n + c1 * a n ≤ c * a n := by
          rw [hcdef]; have := ha0 n; nlinarith
        linarith)
      (fun n => by
        rw [ht' n]; have := ht2 n; have := ha0 n
        nlinarith)
  · 
    refine Eventually.of_forall fun n => ?_
    filter_upwards [hgood] with ω hg
    set y := N.process.path (x n) (s n) ω
    have h1 : g n y ≤ ENNReal.ofReal (nsize N y) + ENNReal.ofReal (b' * ((t' n : ℝ) + 1)) := by
      refine (hb' y (t' n)).trans ?_
      rw [ENNReal.ofReal_add (by unfold nsize stateSize; positivity) (by positivity)]
    have h2 := size_le_restart N ω hg (x n) (hQ ω hg (x n)) (s n)
    have h3 : ι n * ENNReal.ofReal (nsize N (x n)) ≤ 1 := by
      rw [hι, ← ENNReal.ofReal_mul (by have := ha0 n; positivity), ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [one_div_mul_eq_div, div_le_one (ha0 n)]; exact hxa n
    have h4 : ι n * ENNReal.ofReal (b' * ((t' n : ℝ) + 1)) ≤ ENNReal.ofReal (b' * (2 * c + 1)) := by
      rw [hι, ← ENNReal.ofReal_mul (by have := ha0 n; positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [one_div_mul_eq_div, div_le_iff₀ (ha0 n)]
      have h5 : (t' n : ℝ) + 1 ≤ (2 * c + 1) * a n := by
        rw [ht' n]; have := ht2 n; have := ha n; nlinarith
      calc b' * ((t' n : ℝ) + 1) ≤ b' * ((2 * c + 1) * a n) :=
            mul_le_mul_of_nonneg_left h5 hb'0
        _ = _ := by ring
    have h6 : ι n * (K : ℝ≥0∞) ≤ K := by
      calc ι n * (K : ℝ≥0∞) ≤ 1 * K := by gcongr; exact hι1 n
        _ = K := one_mul _
    simp only [f]
    calc ι n * g n y ≤ ι n * (ENNReal.ofReal (nsize N (x n)) + K +
          ∑ k, (if 0 < N.parameters.data.lam k then
            renewalCount (fun i => U.draw 0 k i ω) (s n) else 0) +
          (∑ k, (if 0 < N.parameters.data.lam k then
            renewalMax (fun i => U.draw 0 k i ω) (s n) else 0) +
          ∑ k, renewalMax (fun i => U.draw 1 k i ω) (s n)) +
          ENNReal.ofReal (b' * ((t' n : ℝ) + 1))) := by
          gcongr
          exact h1.trans (add_le_add_left h2 _)
      _ = ι n * ENNReal.ofReal (nsize N (x n)) + ι n * K +
          ∑ k, ι n * (if 0 < N.parameters.data.lam k then
            renewalCount (fun i => U.draw 0 k i ω) (s n) else 0) +
          ι n * (∑ k, (if 0 < N.parameters.data.lam k then
            renewalMax (fun i => U.draw 0 k i ω) (s n) else 0) +
          ∑ k, renewalMax (fun i => U.draw 1 k i ω) (s n)) +
          ι n * ENNReal.ofReal (b' * ((t' n : ℝ) + 1)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 1 + K + ∑ k, (if 0 < N.parameters.data.lam k then
            ι n * renewalCount (fun i => U.draw 0 k i ω) (s n) else 0) +
          ι n * (∑ k, (if 0 < N.parameters.data.lam k then
            renewalMax (fun i => U.draw 0 k i ω) (s n) else 0) +
          ∑ k, renewalMax (fun i => U.draw 1 k i ω) (s n)) +
          ENNReal.ofReal (b' * (2 * c + 1)) := by
          gcongr with k
          split_ifs <;> simp
      _ = _ := by ring
  · refine Eventually.of_forall fun n k => ?_
    by_cases hk : 0 < N.parameters.data.lam k
    · simp only [if_pos hk]
      refine (scaled_sq_le N (C k) k (hC k hk) (a n) (s n) c1 (ha n) (s n).2
        (by rw [hs n])).trans ?_
      apply ENNReal.ofReal_le_ofReal
      exact Finset.single_le_sum (f := fun k => |C k| * (c1 + 1) ^ 2)
        (fun k _ => by positivity) (Finset.mem_univ k)
    · simp only [if_neg hk]; simp
  · 
    have hXm : ∀ n k, Measurable (fun ω => if 0 < N.parameters.data.lam k then
        renewalMax (fun i => U.draw 0 k i ω) (s n) else 0) := by
      intro n k
      by_cases hk : 0 < N.parameters.data.lam k
      · simp only [if_pos hk]; exact (rm0 N k hk).2.1 _
      · simp only [if_neg hk]; exact measurable_const
    have e : ∀ n, ∫⁻ ω, ι n * (∑ k, (if 0 < N.parameters.data.lam k then
        renewalMax (fun i => U.draw 0 k i ω) (s n) else 0) +
        ∑ k, renewalMax (fun i => U.draw 1 k i ω) (s n)) ∂μ =
        ∑ k, ι n * ∫⁻ ω, (if 0 < N.parameters.data.lam k then
          renewalMax (fun i => U.draw 0 k i ω) (s n) else 0) ∂μ +
        ∑ k, ι n * ∫⁻ ω, renewalMax (fun i => U.draw 1 k i ω) (s n) ∂μ := by
      intro n
      rw [lintegral_const_mul' _ _ (hιt n),
        lintegral_add_right _ (Finset.measurable_fun_sum _ fun k _ => (rm1 N k).2.1 _),
        lintegral_finsetSum _ fun k _ => hXm n k,
        lintegral_finsetSum _ fun k _ => (rm1 N k).2.1 _, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [e]
    have hd : 0 < c1 := by linarith
    have hX : ∀ k, Tendsto (fun n => ι n * ∫⁻ ω, (if 0 < N.parameters.data.lam k then
        renewalMax (fun i => U.draw 0 k i ω) (s n) else 0) ∂μ) atTop (𝓝 0) := by
      intro k
      by_cases hk : 0 < N.parameters.data.lam k
      · simp only [if_pos hk]
        exact tendsto_scaled_M _ (rm0 N k hk).2.2.2.2 a (fun n => s n) c1 c1 hd hd.le ha hat
          (fun n => (hs n).ge) (fun n => (hs n).le)
      · simp only [if_neg hk, lintegral_zero, mul_zero]; exact tendsto_const_nhds
    have hY : ∀ k, Tendsto (fun n => ι n * ∫⁻ ω, renewalMax (fun i => U.draw 1 k i ω) (s n) ∂μ)
        atTop (𝓝 0) := fun k =>
      tendsto_scaled_M _ (rm1 N k).2.2.2.2 a (fun n => s n) c1 c1 hd hd.le ha hat
        (fun n => (hs n).ge) (fun n => (hs n).le)
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin K)) (fun k _ => hX k)
    have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin K)) (fun k _ => hY k)
    simp only [Finset.sum_const_zero] at h1 h2
    simpa using h1.add h2

end net
end BQ4_DR

open BramsonQueueing.FIFOKelly MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

theorem solution {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (hQ : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω)
    (hF : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S,
      FIFO N.parameters (networkPaths N x ω))
    (hA : Associated N (fifoModel N.parameters))
    (hS : FluidStable (fifoModel N.parameters).Solution) :
    ∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ (x : S) (t : ℝ≥0),
      c * max (nsize N x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (nsize N x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition t x) ≤
        ENNReal.ofReal ((1 - ε) * max (nsize N x) κ₀) := by
  obtain ⟨Nf, hNf, hS'⟩ := hS
  set c := BQ4_DR.c1N N + Nf * BQ4_DR.BjN N + 1 with hcdef
  have hc : 0 < c := by
    have := BQ4_DR.c1N_ge N; have := BQ4_DR.BjN_pos N; positivity
  suffices h : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (x : S) (t : ℝ≥0),
      c * max (nsize N x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (nsize N x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition t x) ≤
        ENNReal.ofReal ((1 - 1 / 2) * max (nsize N x) κ₀) by
    obtain ⟨κ₀, hκ, h⟩ := h
    exact ⟨c, 1 / 2, κ₀, hc, by norm_num, by norm_num, hκ, h⟩
  by_contra hcon
  push Not at hcon
  have hex : ∀ n : ℕ, ∃ (x : S) (t : ℝ≥0), c * max (nsize N x) ((n : ℝ) + 1) ≤ (t : ℝ) ∧
      (t : ℝ) ≤ 2 * (c * max (nsize N x) ((n : ℝ) + 1)) ∧
      ENNReal.ofReal ((1 - 1 / 2) * max (nsize N x) ((n : ℝ) + 1)) <
        ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition t x) :=
    fun n => hcon _ (by positivity)
  choose x t h1 h2 h3 using hex
  set a : ℕ → ℝ := fun n => max (nsize N (x n)) ((n : ℝ) + 1) with hadef
  have ha : ∀ n, 1 ≤ a n := fun n =>
    le_max_of_le_right (by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith)
  have hat : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hout := BQ4_DR.outer N hQ hF hA Nf hNf hS' x a t ha hat (fun n => le_max_left _ _)
    (fun n => h1 n) (fun n => by have := h2 n; simp only [a] at this ⊢; linarith)
  have hev := (ENNReal.tendsto_nhds_zero.1 hout) (ENNReal.ofReal (1 / 4)) (by norm_num)
  obtain ⟨n, hn⟩ := hev.exists
  have ha0 : 0 < a n := lt_of_lt_of_le one_pos (ha n)
  have hlow : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / a n) *
      ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition (t n) (x n)) := by
    calc ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / a n) *
          ENNReal.ofReal ((1 - 1 / 2) * a n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; ring
      _ ≤ _ := by gcongr; exact (h3 n).le
  have := hlow.trans hn
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this
