-- Prove2me | solution 1 for PrescAnalytics.KNN.nn_covering_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:51.18713+00:00
-- url     : https://prove2.me/submissions/58c42eb9-800c-40ca-8624-b417f29021f8

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace PrescAnalytics.KNN.Aux_nn_covering_lemma

theorem geom {d : ℕ} (x x' z c : EuclideanSpace ℝ (Fin d)) (hx : x ≠ z) (hx' : x' ≠ z)
    (hu : ‖x - z‖⁻¹ • (x - z) ∈ Metric.ball c (1/2))
    (hv : ‖x' - z‖⁻¹ • (x' - z) ∈ Metric.ball c (1/2))
    (hle : dist x' z ≤ dist x z) : dist x' x < dist x z := by
  rw [dist_eq_norm, dist_eq_norm] at hle
  rw [dist_eq_norm, dist_eq_norm]
  have hx'x : x' - x = (x' - z) - (x - z) := by abel
  rw [hx'x]
  set w := x - z with hw
  set w' := x' - z with hw'
  have ha : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hb : 0 < ‖w'‖ := norm_pos_iff.2 (sub_ne_zero.2 hx')
  have huv : ‖‖w‖⁻¹ • w - ‖w'‖⁻¹ • w'‖ < 1 := by
    have h1 := dist_triangle_right (‖w‖⁻¹ • w) (‖w'‖⁻¹ • w') c
    rw [Metric.mem_ball] at hu hv
    rw [← dist_eq_norm]; linarith
  have hnu : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
  have hnv : ‖‖w'‖⁻¹ • w'‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb.ne']
  have key := norm_sub_sq_real (‖w‖⁻¹ • w) (‖w'‖⁻¹ • w')
  rw [hnu, hnv, real_inner_smul_left, real_inner_smul_right] at key
  have hsq : ‖‖w‖⁻¹ • w - ‖w'‖⁻¹ • w'‖ ^ 2 < 1 := by
    have h0 := norm_nonneg (‖w‖⁻¹ • w - ‖w'‖⁻¹ • w')
    nlinarith
  have hhalf : 1 / 2 < ‖w‖⁻¹ * (‖w'‖⁻¹ * ⟪w, w'⟫) := by linarith
  have hin : ‖w‖ * ‖w'‖ < 2 * ⟪w, w'⟫ := by
    have hab : 0 < ‖w‖ * ‖w'‖ := mul_pos ha hb
    have heq : ⟪w, w'⟫ = (‖w‖ * ‖w'‖) * (‖w‖⁻¹ * (‖w'‖⁻¹ * ⟪w, w'⟫)) := by
      field_simp
    rw [heq]; nlinarith
  have key2 := norm_sub_sq_real w' w
  rw [real_inner_comm] at key2
  have h3 : ‖w' - w‖ ^ 2 < ‖w‖ ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3

theorem chain_bound {α : Type*} [MeasurableSpace α] (ν : Measure α) (p : ENNReal)
    (G : ℝ → Set α) (hG : Monotone G) (D : Set ℝ) (hD : ∀ s ∈ D, ν (G s) ≤ p) :
    ν (⋃ s ∈ D, G s) ≤ p := by
  have seq_case : ∀ u : ℕ → ℝ, (∀ n, u n ∈ D) → (∀ s ∈ D, ∃ n, s ≤ u n) →
      ν (⋃ s ∈ D, G s) ≤ p := by
    intro u huD hcof
    have hsub : (⋃ s ∈ D, G s) ⊆ ⋃ n, G (u n) := by
      intro y hy
      simp only [Set.mem_iUnion] at hy ⊢
      obtain ⟨s, hs, hy⟩ := hy
      obtain ⟨n, hn⟩ := hcof s hs
      exact ⟨n, hG hn hy⟩
    have hdir : Directed (· ⊆ ·) (fun n => G (u n)) := by
      intro n m
      rcases le_total (u n) (u m) with h | h
      · exact ⟨m, hG h, le_rfl⟩
      · exact ⟨n, le_rfl, hG h⟩
    calc ν (⋃ s ∈ D, G s) ≤ ν (⋃ n, G (u n)) := measure_mono hsub
      _ = ⨆ n, ν (G (u n)) := hdir.measure_iUnion
      _ ≤ p := iSup_le fun n => hD _ (huD n)
  rcases D.eq_empty_or_nonempty with hDe | hDne
  · simp [hDe]
  by_cases hmax : ∃ m ∈ D, ∀ s ∈ D, s ≤ m
  · obtain ⟨m, hm, hmax⟩ := hmax
    exact seq_case (fun _ => m) (fun _ => hm) (fun s hs => ⟨0, hmax s hs⟩)
  push Not at hmax
  by_cases hbdd : BddAbove D
  · obtain ⟨u, -, hlim, huD⟩ := exists_seq_tendsto_sSup hDne hbdd
    refine seq_case u huD fun s hs => ?_
    have hlt : s < sSup D := by
      obtain ⟨s', hs', hss'⟩ := hmax s hs
      exact lt_of_lt_of_le hss' (le_csSup hbdd hs')
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
    exact ⟨n, hn.le⟩
  · rw [not_bddAbove_iff] at hbdd
    choose u huD hu using fun n : ℕ => hbdd (n : ℝ)
    refine seq_case u huD fun s hs => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact ⟨n, hn.trans (hu n).le⟩

end PrescAnalytics.KNN.Aux_nn_covering_lemma

open PrescAnalytics.KNN.Aux_nn_covering_lemma in
theorem solution (d : ℕ) :
    ∃ γ : ℕ, ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d) → ℝ)
      (p : ENNReal), (∀ x, ν (Metric.ball x (r x)) ≤ p) →
      ∀ z, ν {x | x ≠ z ∧ dist x z ≤ r x} ≤ γ * p := by
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (by norm_num : (0:ℝ) < 1/2)
  refine ⟨ht.toFinset.card, fun ν r p hp z => ?_⟩
  set A : Set (EuclideanSpace ℝ (Fin d)) := {x | x ≠ z ∧ dist x z ≤ r x} with hA
  let Cn : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun c => {x | x ≠ z ∧ ‖x - z‖⁻¹ • (x - z) ∈ Metric.ball c (1/2)}
  have hsub : A ⊆ ⋃ c ∈ ht.toFinset, A ∩ Cn c := by
    intro x hx
    have hxs : ‖x - z‖⁻¹ • (x - z) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hx.1))]
    have h2 := hcov hxs
    rw [Set.mem_iUnion₂] at h2
    obtain ⟨c, hc, hball⟩ := h2
    rw [Set.mem_iUnion₂]
    exact ⟨c, ht.mem_toFinset.2 hc, hx, hx.1, hball⟩
  have hpiece : ∀ c, ν (A ∩ Cn c) ≤ p := by
    intro c
    let G : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun s => Cn c ∩ Metric.closedBall z s
    have hG : Monotone G := fun s s' h =>
      Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall h)
    have hsub2 : A ∩ Cn c ⊆ ⋃ s ∈ (fun x => dist x z) '' (A ∩ Cn c), G s := by
      intro x hx
      rw [Set.mem_iUnion₂]
      exact ⟨dist x z, ⟨x, hx, rfl⟩, hx.2, Metric.mem_closedBall.2 le_rfl⟩
    refine (measure_mono hsub2).trans (chain_bound ν p G hG _ ?_)
    rintro s ⟨x, hx, rfl⟩
    refine (measure_mono ?_).trans (hp x)
    intro x' hx'
    rw [Metric.mem_ball]
    exact lt_of_lt_of_le (geom x x' z c hx.1.1 hx'.1.1 hx.2.2 hx'.1.2
      (Metric.mem_closedBall.1 hx'.2)) hx.1.2
  calc ν A ≤ ν (⋃ c ∈ ht.toFinset, A ∩ Cn c) := measure_mono hsub
    _ ≤ ∑ c ∈ ht.toFinset, ν (A ∩ Cn c) := measure_biUnion_finset_le _ _
    _ ≤ ∑ c ∈ ht.toFinset, p := Finset.sum_le_sum fun c _ => hpiece c
    _ = ht.toFinset.card * p := by simp
