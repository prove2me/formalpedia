-- Prove2me | solution 1 for DiestelGraphTheory.four_arc_sectors
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:30:10.763046+00:00
-- url     : https://prove2.me/submissions/22e0e182-9113-4067-bb2e-d12db13d7184

import Theorems.hex_39.hex_ef.Thm_DiestelGraphTheory_polygonal_arc_local_segment
import Theorems.hex_b1.hex_bb.Thm_DiestelGraphTheory_four_straight_spoke_sectors

open Set DiestelGraphTheory

theorem solution (o : ℝ × ℝ) (x : Fin 4 → ℝ × ℝ) (e : Fin 4 → Set (ℝ × ℝ))
    (hArc : ∀ i, IsArcBetween (e i) o (x i))
    (hMeet : ∀ i j, i ≠ j → e i ∩ e j ⊆ {o}) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ δ : ℝ, 0 < δ →
      ∃ r : ℝ, 0 < r ∧ r < δ ∧
        ∃ U W : Set (ℝ × ℝ), IsOpen U ∧ IsOpen W ∧ IsPreconnected U ∧ IsPreconnected W ∧
          Disjoint U W ∧ U ∪ W = Metric.ball o r \ (e (σ 0) ∪ e (σ 2)) ∧
          (U ∩ e (σ 1)).Nonempty ∧ (W ∩ e (σ 3)).Nonempty := by
  classical
  choose b hne hSub r hr hLocal using fun i => polygonal_arc_local_segment (hArc i)
  have hMeetSeg (i j : Fin 4) (h : i ≠ j) :
      segment ℝ o (b i) ∩ segment ℝ o (b j) ⊆ {o} :=
    fun _ z => hMeet i j h ⟨hSub i z.1, hSub j z.2⟩
  obtain ⟨σ, hσ⟩ := four_straight_spoke_sectors o b hne hMeetSeg
  refine ⟨σ, ?_⟩
  intro δ hδ
  let d (i : Fin 4) := min (r i) (dist (b i) o)
  have hdpos (i : Fin 4) : 0 < d i :=
    lt_min (hr i) (dist_pos.mpr (hne i))
  have hNonempty : (Finset.univ : Finset (Fin 4)).Nonempty := ⟨0, Finset.mem_univ _⟩
  let dmin := Finset.univ.inf' hNonempty d
  have hdmin : 0 < dmin := (Finset.lt_inf'_iff hNonempty).mpr fun i _ => hdpos i
  let ρ := min (δ / 2) dmin
  have hρ : 0 < ρ := lt_min (by linarith) hdmin
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hρd (i : Fin 4) : ρ ≤ d i :=
    (min_le_right _ _).trans (Finset.inf'_le d (Finset.mem_univ i))
  have leRadius (i : Fin 4) : ρ ≤ r i := (hρd i).trans (min_le_left _ _)
  have leEndpoint (i : Fin 4) : ρ ≤ dist (b i) o := (hρd i).trans (min_le_right _ _)
  obtain ⟨U, W, hU, hW, hUc, hWc, hDisj, hCover, hHitU, hHitW⟩ :=
    hσ ρ hρ leEndpoint
  refine ⟨ρ, hρ, hρδ, U, W, hU, hW, hUc, hWc, hDisj, ?_, ?_, ?_⟩
  · rw [hCover]
    ext p
    have equiv (i : Fin 4) (hp : p ∈ Metric.ball o ρ) :
        p ∈ e i ↔ p ∈ segment ℝ o (b i) := by
      have hb : p ∈ Metric.ball o (r i) := Metric.ball_subset_ball (leRadius i) hp
      exact ⟨fun he => (show p ∈ segment ℝ o (b i) ∩ Metric.ball o (r i) from
          hLocal i ▸ ⟨he, hb⟩).1, fun hs => hSub i hs⟩
    change (p ∈ Metric.ball o ρ ∧ ¬ (p ∈ segment ℝ o (b (σ 0)) ∨ p ∈ segment ℝ o (b (σ 2)))) ↔
      (p ∈ Metric.ball o ρ ∧ ¬ (p ∈ e (σ 0) ∨ p ∈ e (σ 2)))
    by_cases hp : p ∈ Metric.ball o ρ
    · rw [equiv (σ 0) hp, equiv (σ 2) hp]
    · simp only [hp, false_and]
  · obtain ⟨z, hzU, hz⟩ := hHitU
    exact ⟨z, hzU, hSub _ hz⟩
  · obtain ⟨z, hzW, hz⟩ := hHitW
    exact ⟨z, hzW, hSub _ hz⟩
