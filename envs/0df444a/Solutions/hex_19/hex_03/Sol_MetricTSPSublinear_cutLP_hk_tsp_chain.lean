-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_hk_tsp_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:26:37.949311+00:00
-- url     : https://prove2.me/submissions/2847aeda-9aca-400f-b93c-51233031a3fe

import Theorems.hex_fd.hex_ca.Thm_MetricTSPSublinear_tour_heldKarp
import Theorems.hex_11.hex_df.Thm_MetricTSPSublinear_cutLP_le_half_subtour

open MetricTSPSublinear in
theorem solution {n : ℕ} (hn : 3 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    2 * cutLP d Finset.univ ≤ MetricTSP.hkValue d ∧ MetricTSP.hkValue d ≤ MetricTSP.tspOpt d := by
  have hdn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  obtain ⟨x0, hx0, -⟩ := tour_heldKarp hn d hd.2.1 1
  refine ⟨(cutLP_le_half_subtour d hd).2 ⟨x0, hx0⟩, ?_⟩
  have hbdd : BddBelow {t : ℝ | ∃ x : Fin n → Fin n → ℝ, MetricTSP.IsHeldKarp x ∧
      t = (1 / 2) * ∑ u, ∑ v, d u v * x u v} := by
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hdn u v) (hx.2.2.1 u v))
  unfold MetricTSP.tspOpt
  refine le_csInf ⟨_, 1, rfl⟩ ?_
  rintro t ⟨π, rfl⟩
  obtain ⟨x, hx, hcost⟩ := tour_heldKarp hn d hd.2.1 π
  exact csInf_le hbdd ⟨x, hx, hcost.symm⟩
