-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_le_card_diam
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:37:09.14584+00:00
-- url     : https://prove2.me/submissions/61232aab-41c9-4c1a-9e79-420344634479

import Theorems.hex_d0.hex_3e.Thm_MetricTSPSublinear_cutLP_le_half_cycle

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (D : ℝ) (hD : ∀ u ∈ S, ∀ v ∈ S, d u v ≤ D) :
    cutLP d S ≤ (S.card : ℝ) * D / 2 := by
  let e := S.equivFin
  let f : Fin S.card → Fin n := fun i => (e.symm i).1
  have hS : ∀ v, v ∈ S ↔ ∃ i, f i = v := by
    intro v
    constructor
    · intro hv; exact ⟨e ⟨v, hv⟩, by simp [f]⟩
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
  have h := cutLP_le_half_cycle d hd S S.card f hS
  have hsum : ∑ i, d (f i) (f (finRotate S.card i)) ≤ ∑ _i : Fin S.card, D :=
    Finset.sum_le_sum (fun i _ => hD _ (e.symm i).2 _ (e.symm _).2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith
