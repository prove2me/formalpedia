-- Prove2me | solution 1 for MetricTSPSublinear.cycle_metric_tsp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:11:02.258191+00:00
-- url     : https://prove2.me/submissions/d738aa5e-7c60-4369-840d-91c3d69a05e0

import Theorems.hex_41.hex_c6.Thm_MetricTSPSublinear_cycle_metric_cutLP
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3

namespace CycleTspAux

theorem cyc_tri (n a b c : ℝ) (ha : 0 ≤ a) (ha' : a < n) (hb : 0 ≤ b) (hb' : b < n)
    (hc : 0 ≤ c) (hc' : c < n) :
    min |a - c| (n - |a - c|) ≤ min |a - b| (n - |a - b|) + min |b - c| (n - |b - c|) := by
  have key : ∀ p q r s t u : ℝ, (p ≤ r + t ∨ q ≤ r + t) → (p ≤ r + u ∨ q ≤ r + u) →
      (p ≤ s + t ∨ q ≤ s + t) → (p ≤ s + u ∨ q ≤ s + u) → min p q ≤ min r s + min t u := by
    intro p q r s t u h1 h2 h3 h4
    rcases min_cases r s with ⟨hr, _⟩ | ⟨hr, _⟩ <;> rcases min_cases t u with ⟨ht, _⟩ | ⟨ht, _⟩ <;>
      rw [hr, ht]
    · rcases h1 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans h
    · rcases h2 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans h
    · rcases h3 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans h
    · rcases h4 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans h
  apply key <;>
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, h1, h2, h3] <;>
    first
    | (left; linarith)
    | (right; linarith)

end CycleTspAux

open MetricTSPSublinear CycleTspAux in
theorem solution (n : ℕ) (hn : 3 ≤ n) :
    MetricTSP.tspOpt (fun i j : Fin n =>
        min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) = (n : ℝ) ∧
    MetricTSP.tspOpt (fun i j : Fin n =>
        min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) =
      2 * cutLP (fun i j : Fin n =>
        min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) Finset.univ := by
  classical
  set c : Fin n → Fin n → ℝ := fun i j =>
    min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) with hc
  have hlt : ∀ i j : Fin n, |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| < n := by
    intro i j
    have hi : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.isLt
    have hj : ((j : ℕ) : ℝ) < n := by exact_mod_cast j.isLt
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    rw [abs_lt]; constructor <;> linarith
  have hmet : DoublingMST.IsMetric c := by
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
    · constructor
      · intro h
        have h' : |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| = 0 := by
          rcases min_cases |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| ((n : ℝ) - |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)|)
            with ⟨h1, _⟩ | ⟨h1, _⟩
          · simp only [hc] at h; rw [h1] at h; exact h
          · simp only [hc] at h; rw [h1] at h; have := hlt x y; linarith
        rw [abs_eq_zero, sub_eq_zero, Nat.cast_inj] at h'
        exact Fin.val_inj.mp h'
      · rintro rfl; simp [hc]
    · simp only [hc]; rw [abs_sub_comm]
    · exact cyc_tri n _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast x.isLt) (Nat.cast_nonneg _)
        (by exact_mod_cast y.isLt) (Nat.cast_nonneg _) (by exact_mod_cast z.isLt)
  have hK : cutLP c Finset.univ = (n : ℝ) / 2 := cycle_metric_cutLP n hn
  have hlow : (n : ℝ) ≤ MetricTSP.tspOpt c := by
    have := le_trans (le_max_right _ _) (claim_3_3 c hmet).1
    rw [hK] at this; linarith
  have hup : MetricTSP.tspOpt c ≤ n := by
    unfold MetricTSP.tspOpt
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hstep : ∀ i : Fin (m + 3), c i (finRotate (m + 3) i) = 1 := by
      intro i
      simp only [hc]
      rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · have hv : (((finRotate (m + 3) k.castSucc) : ℕ) : ℝ) = ((k.castSucc : Fin (m + 3)) : ℕ) + 1 := by
          rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last k)]; push_cast; ring
        rw [hv, show (((k.castSucc : Fin (m + 3)) : ℕ) : ℝ) - ((((k.castSucc : Fin (m + 3)) : ℕ) : ℝ) + 1)
          = -1 by ring]
        push_cast
        rw [abs_neg, abs_one, min_eq_left (by linarith)]
      · rw [finRotate_last]
        simp only [Fin.val_last, Fin.val_zero]
        push_cast
        rw [sub_zero, abs_of_nonneg (by positivity), min_eq_right (by linarith)]
        ring
    have htour : MetricTSP.tourCost c (Equiv.refl _) = ((m + 3 : ℕ) : ℝ) := by
      unfold MetricTSP.tourCost
      simp only [Equiv.refl_apply, hstep]
      simp
    have hnn : ∀ u v, 0 ≤ c u v := by
      intro u v
      have h := hmet.2.2 u v u
      rw [(hmet.1 u u).2 rfl, hmet.2.1 v u] at h
      linarith
    rw [← htour]
    refine csInf_le ⟨0, ?_⟩ ⟨Equiv.refl _, rfl⟩
    rintro t ⟨π, rfl⟩
    exact Finset.sum_nonneg (fun i _ => hnn _ _)
  have hT := le_antisymm hup hlow
  exact ⟨hT, by rw [hT, hK]; ring⟩
