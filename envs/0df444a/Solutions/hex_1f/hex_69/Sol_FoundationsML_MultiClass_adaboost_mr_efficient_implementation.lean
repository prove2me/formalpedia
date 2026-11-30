-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_efficient_implementation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:34:10.299636+00:00
-- url     : https://prove2.me/submissions/5f919b5d-d565-4d45-8f28-0769a76f400b

import Mathlib

open Finset in
theorem solution (m k : ℕ) (Y : Fin m → Finset (Fin k)) (v h : Fin m → Fin k → ℝ) (α : ℝ) :
    (∑ i, ∑ l0 ∈ univ \ Y i, ∑ l1 ∈ Y i,
        v i l0 * v i l1 * Real.exp (1 / 2 * α * (h i l0 - h i l1)) =
      ∑ i, (∑ l ∈ univ \ Y i, v i l * Real.exp (1 / 2 * α * h i l)) *
        (∑ l ∈ Y i, v i l * Real.exp (-(1 / 2 * α * h i l)))) ∧
    (∀ Z : ℝ, 0 < Z → ∀ i, ∀ l0 ∉ Y i, ∀ l1 ∈ Y i,
      v i l0 * v i l1 * Real.exp (1 / 2 * α * (h i l0 - h i l1)) / Z =
        (v i l0 * Real.exp (-(1 / 2 * α * (if l0 ∈ Y i then 1 else -1) * h i l0)) / Real.sqrt Z) *
        (v i l1 * Real.exp (-(1 / 2 * α * (if l1 ∈ Y i then 1 else -1) * h i l1)) / Real.sqrt Z)) ∧
    (1 / 2 * ∑ i, ∑ l0 ∈ univ \ Y i, ∑ l1 ∈ Y i, v i l0 * v i l1 * (h i l1 - h i l0) =
      ∑ i, ∑ l, (1 / 2 * v i l *
          ∑ l' ∈ univ.filter (fun l' => (if l' ∈ Y i then (1:ℝ) else -1) ≠
            (if l ∈ Y i then 1 else -1)), v i l') *
        (if l ∈ Y i then 1 else -1) * h i l) := by
  refine ⟨?_, ?_, ?_⟩
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_mul_sum]
    refine sum_congr rfl fun l0 _ => sum_congr rfl fun l1 _ => ?_
    rw [show 1 / 2 * α * (h i l0 - h i l1) = 1 / 2 * α * h i l0 + -(1 / 2 * α * h i l1) by ring,
      Real.exp_add]
    ring
  · intro Z hZ i l0 hl0 l1 hl1
    rw [if_neg hl0, if_pos hl1]
    have hs : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZ.le
    have hsp : 0 < Real.sqrt Z := Real.sqrt_pos.2 hZ
    rw [div_mul_div_comm, hs]
    congr 1
    rw [show 1 / 2 * α * (h i l0 - h i l1) = -(1 / 2 * α * -1 * h i l0) + -(1 / 2 * α * 1 * h i l1) by
      ring, Real.exp_add]
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hcomp : univ \ Y i = (Y i)ᶜ := (compl_eq_univ_sdiff _).symm
    rw [hcomp, ← sum_add_sum_compl (Y i)]
    -- simplify the filters
    have f1 : ∀ l ∈ Y i, univ.filter (fun l' => (if l' ∈ Y i then (1:ℝ) else -1) ≠
        (if l ∈ Y i then 1 else -1)) = (Y i)ᶜ := by
      intro l hl
      ext l'
      simp only [mem_filter, mem_univ, true_and, mem_compl, if_pos hl]
      split_ifs with h' <;> norm_num [h']
    have f2 : ∀ l ∈ (Y i)ᶜ, univ.filter (fun l' => (if l' ∈ Y i then (1:ℝ) else -1) ≠
        (if l ∈ Y i then 1 else -1)) = Y i := by
      intro l hl
      rw [mem_compl] at hl
      ext l'
      simp only [mem_filter, mem_univ, true_and, if_neg hl]
      split_ifs with h' <;> norm_num [h']
    have R1 : ∑ l ∈ Y i, (1 / 2 * v i l *
          ∑ l' ∈ univ.filter (fun l' => (if l' ∈ Y i then (1:ℝ) else -1) ≠
            (if l ∈ Y i then 1 else -1)), v i l') * (if l ∈ Y i then 1 else -1) * h i l =
        ∑ l ∈ Y i, ∑ l' ∈ (Y i)ᶜ, 1 / 2 * v i l * v i l' * h i l := by
      refine sum_congr rfl fun l hl => ?_
      rw [f1 l hl, if_pos hl, mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun l' _ => ?_
      ring
    have R2 : ∑ l ∈ (Y i)ᶜ, (1 / 2 * v i l *
          ∑ l' ∈ univ.filter (fun l' => (if l' ∈ Y i then (1:ℝ) else -1) ≠
            (if l ∈ Y i then 1 else -1)), v i l') * (if l ∈ Y i then 1 else -1) * h i l =
        ∑ l ∈ (Y i)ᶜ, ∑ l' ∈ Y i, -(1 / 2 * v i l * v i l' * h i l) := by
      refine sum_congr rfl fun l hl => ?_
      rw [f2 l hl, if_neg (mem_compl.1 hl), mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun l' _ => ?_
      ring
    rw [R1, R2, sum_comm (s := Y i) (t := (Y i)ᶜ), ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun l0 _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun l1 _ => ?_
    ring
