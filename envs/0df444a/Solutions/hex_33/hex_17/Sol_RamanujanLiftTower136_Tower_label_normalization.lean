-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.label_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:38:26.047202+00:00
-- url     : https://prove2.me/submissions/c7df48e7-f032-4075-b9f8-626afa4d2a8e

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower.LX136
open RamanujanLiftTower136.Tower

theorem vl_iff (m l : Fin 8 → ℤ) : vectorLex m l = true ↔ toLex m ≤ toLex l := by
  rw [le_iff_lt_or_eq]
  unfold vectorLex
  simp only [decide_eq_true_eq]
  constructor
  · rintro (h | ⟨s, h1, h2⟩)
    · right; rw [h]
    · left; exact ⟨s, fun k hk => h2 k hk, h1⟩
  · rintro (⟨s, h2, h1⟩ | h)
    · right; exact ⟨s, h1, fun k hk => h2 k hk⟩
    · left; exact toLex.injective h

theorem vl_total (m l : Fin 8 → ℤ) : (vectorLex m l || vectorLex l m) = true := by
  rw [Bool.or_eq_true, vl_iff, vl_iff]; exact le_total _ _

theorem vl_trans (m l n : Fin 8 → ℤ) (h1 : vectorLex m l = true) (h2 : vectorLex l n = true) :
    vectorLex m n = true := by
  rw [vl_iff] at *; exact h1.trans h2

theorem vl_antisymm (m l : Fin 8 → ℤ) (h1 : vectorLex m l = true) (h2 : vectorLex l m = true) :
    m = l := by
  rw [vl_iff] at h1 h2; exact toLex.injective (le_antisymm h1 h2)

theorem labels_sorted (p : ℕ) : (labels p).Pairwise (fun a b => vectorLex a b = true) :=
  List.pairwise_mergeSort vl_trans vl_total _

theorem labels_nodup (p : ℕ) : (labels p).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

theorem sign_dichotomy (m : Fin 8 → ℤ) (hm : m ≠ 0) :
    (positiveSign m ∨ positiveSign (-m)) ∧ ¬ (positiveSign m ∧ positiveSign (-m)) := by
  classical
  have hne : (Finset.univ.filter (fun s => m s ≠ 0)).Nonempty := by
    by_contra h
    apply hm; funext s
    by_contra hs
    exact h ⟨s, by simpa using hs⟩
  set s := (Finset.univ.filter (fun s => m s ≠ 0)).min' hne
  have hs : m s ≠ 0 := by
    have := Finset.min'_mem _ hne; simpa using this
  have hbelow : ∀ k : Fin 8, k < s → m k = 0 := by
    intro k hk; by_contra h
    have : s ≤ k := Finset.min'_le _ _ (by simp [h])
    exact absurd hk (not_lt.2 this)
  refine ⟨?_, ?_⟩
  · rcases lt_or_gt_of_ne hs with h | h
    · right; exact ⟨s, by simp; omega, fun k hk => by simp [hbelow k hk]⟩
    · left; exact ⟨s, h, hbelow⟩
  · rintro ⟨⟨s1, h1, h1'⟩, ⟨s2, h2, h2'⟩⟩
    simp only [Pi.neg_apply] at h2 h2'
    rcases lt_trichotomy s1 s2 with h | h | h
    · have := h2' s1 h; omega
    · subst h; omega
    · have := h1' s2 h; omega

theorem fc_neg (m : Fin 8 → ℤ) : fromCoordinates (-m) = -fromCoordinates m := by
  unfold fromCoordinates
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [neg_smul]

end RamanujanLiftTower136.Tower.LX136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ m : Fin 8 → ℤ, m ≠ 0 →
      (positiveSign m ∨ positiveSign (-m)) ∧ ¬ (positiveSign m ∧ positiveSign (-m))) ∧
    (∀ m : Fin 8 → ℤ, fromCoordinates (-m) = -fromCoordinates m) ∧
    (∀ m l : Fin 8 → ℤ, (vectorLex m l || vectorLex l m) = true) ∧
    (∀ m l n : Fin 8 → ℤ, vectorLex m l = true → vectorLex l n = true → vectorLex m n = true) ∧
    (∀ m l : Fin 8 → ℤ, vectorLex m l = true → vectorLex l m = true → m = l) ∧
    (∀ p : ℕ, (labels p).Pairwise (fun a b => vectorLex a b = true) ∧ (labels p).Nodup) := by
  open RamanujanLiftTower136.Tower.LX136 in
  exact ⟨sign_dichotomy, fc_neg, vl_total, vl_trans, vl_antisymm,
    fun p => ⟨labels_sorted p, labels_nodup p⟩⟩
