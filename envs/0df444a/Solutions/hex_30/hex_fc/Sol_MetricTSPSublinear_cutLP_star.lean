-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_star
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:32:06.504294+00:00
-- url     : https://prove2.me/submissions/b67fce28-5b5a-4569-8c7e-66d862af978b

import Theorems.hex_d0.hex_3e.Thm_MetricTSPSublinear_cutLP_le_half_cycle
import Theorems.hex_23.hex_95.Thm_MetricTSPSublinear_cutLP_vertex_dual_lb

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) (r : Fin n → ℝ) (hr : ∀ v ∈ S, 0 ≤ r v)
    (hstar : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d u v = r u + r v) :
    cutLP d S = ∑ v ∈ S, r v := by
  classical
  refine le_antisymm ?_ (cutLP_vertex_dual_lb d hd S hS r hr (fun u hu v hv huv => (hstar u hu v hv huv).ge))
  let f : Fin S.card → Fin n := fun i => (S.equivFin.symm i : Fin n)
  have hfS : ∀ i, f i ∈ S := fun i => (S.equivFin.symm i).2
  have h := cutLP_le_half_cycle d hd S S.card f (by
    intro v
    constructor
    · intro hv
      exact ⟨S.equivFin ⟨v, hv⟩, by simp [f]⟩
    · rintro ⟨i, rfl⟩
      exact hfS i)
  have hle : ∀ i, d (f i) (f (finRotate S.card i)) ≤ r (f i) + r (f (finRotate S.card i)) := by
    intro i
    by_cases heq : f i = f (finRotate S.card i)
    · rw [heq, (hd.1 _ _).2 rfl]
      linarith [hr _ (hfS (finRotate S.card i))]
    · exact (hstar _ (hfS i) _ (hfS _) heq).le
  have hsum : ∑ i, (r (f i) + r (f (finRotate S.card i))) = 2 * ∑ v ∈ S, r v := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i, r (f (finRotate S.card i)) = ∑ i, r (f i) :=
      Equiv.sum_comp (finRotate S.card) (fun i => r (f i))
    have h2 : ∑ i, r (f i) = ∑ v ∈ S, r v := by
      rw [← Finset.sum_coe_sort S]
      exact Equiv.sum_comp S.equivFin.symm (fun v : S => r (v : Fin n))
    rw [h1, h2]; ring
  have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hle i)
  rw [hsum] at this
  linarith
