-- Prove2me | solution 1 for MetricTSPSublinear.star_metric_tsp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:59:46.248156+00:00
-- url     : https://prove2.me/submissions/ce916dfe-1a8e-417e-9f2e-66a6995534a1

import Theorems.hex_30.hex_fc.Thm_MetricTSPSublinear_cutLP_star
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3

open MetricTSPSublinear in
theorem solution {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (r : Fin n → ℝ) (hr : ∀ v, 0 ≤ r v) (hstar : ∀ u v, u ≠ v → d u v = r u + r v) :
    MetricTSP.tspOpt d = 2 * ∑ v, r v ∧ MetricTSP.tspOpt d = 2 * cutLP d Finset.univ := by
  classical
  have hK : cutLP d Finset.univ = ∑ v, r v :=
    cutLP_star d hd Finset.univ (by simpa using hn) r (fun v _ => hr v)
      (fun u _ v _ huv => hstar u v huv)
  have hlow : 2 * ∑ v, r v ≤ MetricTSP.tspOpt d := by
    have := le_trans (le_max_right _ _) (claim_3_3 d hd).1
    rw [hK] at this; exact this
  have hup : MetricTSP.tspOpt d ≤ 2 * ∑ v, r v := by
    unfold MetricTSP.tspOpt
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hne : ∀ i : Fin (m + 2), i ≠ finRotate (m + 2) i := by
      intro i h
      rw [finRotate_apply] at h
      have : (1 : Fin (m + 2)) = 0 := by
        have h' := congrArg (fun z => z - i) h
        simp only [sub_self, add_sub_cancel_left] at h'
        exact h'.symm
      exact absurd this (by simp)
    have htour : MetricTSP.tourCost d (Equiv.refl _) = 2 * ∑ v, r v := by
      unfold MetricTSP.tourCost
      simp only [Equiv.refl_apply]
      rw [Finset.sum_congr rfl (fun i _ => hstar i _ (hne i)), Finset.sum_add_distrib,
        Equiv.sum_comp (finRotate (m + 2)) r]
      ring
    have hnn : ∀ u v, 0 ≤ d u v := by
      intro u v
      have h := hd.2.2 u v u
      rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
      linarith
    refine csInf_le ⟨0, ?_⟩ ⟨Equiv.refl _, htour.symm⟩
    rintro t ⟨π, rfl⟩
    exact Finset.sum_nonneg (fun i _ => hnn _ _)
  have hT := le_antisymm hup hlow
  exact ⟨hT, by rw [hT, hK]⟩
