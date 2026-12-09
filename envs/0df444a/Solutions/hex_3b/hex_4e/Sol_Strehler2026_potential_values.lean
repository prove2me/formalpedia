-- Prove2me | solution 1 for Strehler2026.potential_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:08:14.675821+00:00
-- url     : https://prove2.me/submissions/60af88f0-43ef-4e71-9c94-dee60678f3be

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

lemma start_succ (n : ℕ) : start (n+1) = ({n+1, n+1} : Multiset ℕ) :: start n := by
  unfold start
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_add_right]

lemma goal_succ (n : ℕ) : goal (n+1) = ({1, 1} : Multiset ℕ) :: (goal n).map (Multiset.map (· + 1)) := by
  unfold goal
  rw [List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

lemma mem_start_sum (n v : ℕ) (hv : v ∈ (start n).sum) : 1 ≤ v ∧ v ≤ n := by
  induction n with
  | zero => simp [start] at hv
  | succ n ih =>
    rw [start_succ, List.sum_cons, Multiset.mem_add] at hv
    rcases hv with hv | hv
    · simp at hv; omega
    · have := ih hv; omega

lemma card_start_sum (n : ℕ) : Multiset.card (start n).sum = 2 * n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [start_succ, List.sum_cons, Multiset.card_add, ih]; simp; ring

lemma cross_eq (A B : Multiset ℕ) : cross A B = (A.map fun u : ℕ => (B.map fun v : ℕ => Int.sign ((u : ℤ) - (v : ℤ))).sum).sum := by
  simp [cross, Multiset.map_map]

lemma cross_const (c : ℕ) (B : Multiset ℕ) (s : ℤ) (h : ∀ v ∈ B, Int.sign ((c:ℤ) - v) = s) :
    cross {c, c} B = 2 * s * Multiset.card B := by
  rw [cross_eq]
  simp
  rw [Multiset.map_congr rfl h]; simp; ring

lemma sumSgn_start (n : ℕ) : sumSgn (start n) = 2 * n * (n - 1) := by
  induction n with
  | zero => simp [start, sumSgn]
  | succ n ih =>
    rw [start_succ, sumSgn, ih, cross_const (n+1) _ 1, card_start_sum]
    · push_cast; ring
    · intro v hv
      have := mem_start_sum n v hv
      rw [Int.sign_eq_one_iff_pos]; omega

lemma cross_shift (A B : Multiset ℕ) :
    cross (A.map (· + 1)) (B.map (· + 1)) = cross A B := by
  rw [cross_eq, cross_eq, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro u _
  simp only [Function.comp, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro v _
  push_cast; ring_nf

lemma sum_map_shift (L : List (Multiset ℕ)) :
    (L.map (Multiset.map (· + 1))).sum = (L.sum).map (· + 1) := by
  induction L with
  | nil => simp
  | cons A L ih => simp [ih, Multiset.map_add]

lemma sumSgn_shift (L : List (Multiset ℕ)) :
    sumSgn (L.map (Multiset.map (· + 1))) = sumSgn L := by
  induction L with
  | nil => simp [sumSgn]
  | cons A L ih =>
    simp only [List.map_cons, sumSgn, ih, sum_map_shift, cross_shift]

lemma goal_eq_map (n : ℕ) : goal n = (start n).reverse := by
  unfold goal start
  apply List.ext_getElem <;> simp
  intro i h1
  congr 2 <;> omega

lemma mem_goal_sum (n v : ℕ) (hv : v ∈ (goal n).sum) : 1 ≤ v ∧ v ≤ n := by
  rw [goal_eq_map] at hv
  rw [List.sum_reverse] at hv
  exact mem_start_sum n v hv

lemma card_goal_sum (n : ℕ) : Multiset.card (goal n).sum = 2 * n := by
  rw [goal_eq_map, List.sum_reverse, card_start_sum]

lemma sumSgn_goal (n : ℕ) : sumSgn (goal n) = -(2 * n * (n - 1)) := by
  induction n with
  | zero => simp [goal, sumSgn]
  | succ n ih =>
    rw [goal_succ, sumSgn, sumSgn_shift, ih, sum_map_shift, cross_const 1 _ (-1)]
    · rw [Multiset.card_map, card_goal_sum]; push_cast; ring
    · intro v hv
      rw [Multiset.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      have := mem_goal_sum n w hw
      rw [Int.sign_eq_neg_one_iff_neg]; omega

end Strehler2026

open Strehler2026 in
theorem solution (n : ℕ) :
    Psi (start n) = n * ((n : ℚ) - 1) ∧ Psi (goal n) = -(n * ((n : ℚ) - 1)) := by
  constructor
  · unfold Psi; rw [sumSgn_start]; push_cast; ring
  · unfold Psi; rw [sumSgn_goal]; push_cast; ring
