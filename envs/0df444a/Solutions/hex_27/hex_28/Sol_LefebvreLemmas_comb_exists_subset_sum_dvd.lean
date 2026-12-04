-- Prove2me | solution 1 for LefebvreLemmas.comb_exists_subset_sum_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:38:08.413423+00:00
-- url     : https://prove2.me/submissions/40cbe437-c545-4537-9f9b-3e0db1f14651

import Mathlib

set_option autoImplicit false

private lemma prefix_split (n : ℕ) (a : Fin n → ℤ) (i j : ℕ) (hij : i < j) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < j), a k
      = ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i), a k
        + ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k.val ∧ k.val < j), a k := by
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun k : Fin n => k.val < j)) (fun k : Fin n => k.val < i),
    Finset.filter_filter, Finset.filter_filter]
  congr 2
  · ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma of_lt (n : ℕ) (a : Fin n → ℤ) (i j : ℕ) (hij : i < j) (hj : j ≤ n)
    (h : (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i), a k) % n
      = (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < j), a k) % n) :
    ∃ s : Finset (Fin n), s.Nonempty ∧ (n : ℤ) ∣ ∑ k ∈ s, a k := by
  refine ⟨Finset.univ.filter (fun k : Fin n => i ≤ k.val ∧ k.val < j), ⟨⟨i, by omega⟩, ?_⟩, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · have hd := Int.ModEq.dvd h
    rw [prefix_split n a i j hij, add_sub_cancel_left] at hd
    exact hd

theorem solution (n : ℕ) (hn : 0 < n) (a : Fin n → ℤ) :
    ∃ s : Finset (Fin n), s.Nonempty ∧ (n : ℤ) ∣ ∑ i ∈ s, a i := by
  let P : ℕ → ℤ := fun j => ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < j), a k
  have hc : (Finset.Ico (0 : ℤ) n).card < (Finset.range (n + 1)).card := by simp
  have hmaps : Set.MapsTo (fun j => P j % n) (Finset.range (n + 1) : Set ℕ)
      (Finset.Ico (0 : ℤ) n : Set ℤ) := by
    intro j _
    simp only [Finset.coe_Ico, Set.mem_Ico]
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  obtain ⟨i, hi, j, hj, hij, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact of_lt n a i j h (by omega) hf
  · exact of_lt n a j i h (by omega) hf.symm
