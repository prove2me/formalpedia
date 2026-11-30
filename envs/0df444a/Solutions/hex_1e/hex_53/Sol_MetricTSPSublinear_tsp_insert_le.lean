-- Prove2me | solution 1 for MetricTSPSublinear.tsp_insert_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:22:03.763014+00:00
-- url     : https://prove2.me/submissions/9d629276-64e3-4edf-967d-da173a0fa75a

import Theorems.hex_fa.hex_64.Thm_MetricTSPSublinear_tsp_le_closed_walk

open MetricTSPSublinear in
theorem solution {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (v : Fin n) (hcov : ∀ u, u = v ∨ ∃ j, ι j = u) (j0 : Fin m) :
    MetricTSP.tspOpt d ≤ MetricTSP.tspOpt (fun i j => d (ι i) (ι j)) + 2 * d v (ι j0) := by
  classical
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt)
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  rw [← sub_le_iff_le_add]
  unfold MetricTSP.tspOpt
  refine le_csInf ⟨_, Equiv.refl _, rfl⟩ ?_
  rintro t ⟨σ, rfl⟩
  rw [sub_le_iff_le_add]
  set c : Fin (M + 1) := σ.symm j0 + 1 with hc
  set x : Fin (M + 1) → Fin n := fun t => ι (σ (t + c)) with hx
  set g : Fin (M + 2) → Fin n := Fin.lastCases v x with hg
  have hlast : x (Fin.last M) = ι j0 := by
    simp only [hx, hc]
    rw [← add_assoc, add_comm (Fin.last M) (σ.symm j0), add_assoc, Fin.last_add_one, add_zero,
      Equiv.apply_symm_apply]
  have hsurj : Function.Surjective g := by
    intro u
    rcases hcov u with rfl | ⟨j, rfl⟩
    · exact ⟨Fin.last _, by simp [hg]⟩
    · refine ⟨Fin.castSucc (σ.symm j - c), ?_⟩
      simp [hg, hx]
  have hwalk := tsp_le_closed_walk hn d hd g hsurj
  have hsucc : ∀ t : Fin (M + 1), finRotate (M + 2) t.castSucc = t.succ := by
    intro t
    exact Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last t)]; simp)
  have hS : ∑ i, d (g i) (g (finRotate (M + 2) i)) =
      ∑ t : Fin M, d (x t.castSucc) (x t.succ) + d (x (Fin.last M)) v + d v (x 0) := by
    rw [Fin.sum_univ_castSucc, finRotate_last, Fin.sum_univ_castSucc]
    simp only [hsucc, hg, Fin.lastCases_castSucc, Fin.lastCases_last]
    have h0 : (0 : Fin (M + 2)) = Fin.castSucc (0 : Fin (M + 1)) := rfl
    rw [h0, Fin.lastCases_castSucc]
    have h1 : ∀ t : Fin M, (t.castSucc.succ : Fin (M + 2)) = t.succ.castSucc := fun t => rfl
    simp only [h1, Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last]
  have hT : MetricTSP.tourCost (fun i j => d (ι i) (ι j)) σ =
      ∑ t : Fin M, d (x t.castSucc) (x t.succ) + d (x (Fin.last M)) (x 0) := by
    unfold MetricTSP.tourCost
    rw [← Equiv.sum_comp (Equiv.addRight c)]
    simp only [Equiv.coe_addRight, finRotate_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [hx]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [show t.castSucc + c + 1 = t.succ + c by rw [← Fin.coeSucc_eq_succ, add_right_comm]]
    · rw [show Fin.last M + c + 1 = 0 + c by rw [add_right_comm, Fin.last_add_one]]
  have htri := hd.2.2 v (x (Fin.last M)) (x 0)
  have hsym := hd.2.1 (x (Fin.last M)) v
  rw [hS] at hwalk
  rw [hT]
  rw [hlast] at htri hsym hwalk ⊢
  unfold MetricTSP.tspOpt at hwalk
  linarith
