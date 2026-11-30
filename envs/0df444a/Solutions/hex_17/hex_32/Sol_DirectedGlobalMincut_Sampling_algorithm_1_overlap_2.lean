-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.algorithm_1_overlap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:38:02.193448+00:00
-- url     : https://prove2.me/submissions/ee9d512a-f4b2-4cce-b038-9c84e23642f0

import Mathlib
import Theorems.hex_d3.hex_59.Thm_DirectedGlobalMincut_Sampling_algorithm_1_distribution
import Theorems.hex_0d.hex_e3.Thm_DirectedGlobalMincut_Sampling_tree_card

open Classical
open DirectedGlobalMincut.Sampling

namespace AOV

variable {m : ℕ}

lemma card_inter_eq (U A : Finset (Fin m)) :
    ((U ∩ A).card : ℝ) = ∑ e ∈ A, incidence U e := by
  simp only [incidence]
  rw [Finset.sum_boole]
  congr 2
  ext e; simp [and_comm]

end AOV

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (T' : ι → Finset (Fin m)),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, 0 < p i → IsTree G r (T' i)) ∧
      ∑ i, p i * ((T' i ∩ T).card : ℝ) = ((n : ℝ) - 1 + ∑ e ∈ T, h e) / 2 ∧
      ∑ i, p i * ((T' i \ T).card : ℝ) = ((n : ℝ) - 1 - ∑ e ∈ T, h e) / 2 := by
  obtain ⟨ι, _, p, U, hp0, hp1, hsupp, hmarg⟩ := algorithm_1_distribution G r T hT h h0 htot hcut
  have key : ∀ A : Finset (Fin m), ∑ i, p i * ((U i ∩ A).card : ℝ) =
      ∑ e ∈ A, (incidence T e + h e) / 2 := by
    intro A
    simp_rw [AOV.card_inter_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => hmarg e
  have hTc : ((T.card : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [(tree_card G r T hT).1, Nat.cast_sub (Fin.pos r), Nat.cast_one]
  have hTinc : ∑ e ∈ T, incidence T e = (n : ℝ) - 1 := by
    rw [← AOV.card_inter_eq, Finset.inter_self, hTc]
  refine ⟨ι, inferInstance, p, U, hp0, hp1, fun i hi => (hsupp i hi).1, ?_, ?_⟩
  · rw [key T, ← Finset.sum_div, Finset.sum_add_distrib, hTinc]
  · have hsd : ∀ i, U i \ T = U i ∩ Tᶜ := fun i => by ext e; simp
    simp_rw [hsd]
    rw [key Tᶜ, ← Finset.sum_div]
    have h1 : ∑ e ∈ Tᶜ, (incidence T e + h e) = ∑ e ∈ Tᶜ, h e := by
      apply Finset.sum_congr rfl; intro e he
      rw [Finset.mem_compl] at he
      simp [incidence, he]
    have h2 := Finset.sum_add_sum_compl T h
    rw [h1]; linarith
