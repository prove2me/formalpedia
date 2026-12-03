-- Prove2me | solution 1 for GeneralizedSortingFourCycles.Sorting.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:35:09.039152+00:00
-- url     : https://prove2.me/submissions/2649d29b-52ed-497f-90b9-5743b1aaa723

import Mathlib
import Definitions.hex_5b.hex_29.Def_GeneralizedSortingFourCycles_Sorting_CycleModel

open Finset

lemma gs1_offdiag {n : ℕ} (F : Fin n → Fin n → ℝ) :
    ∑ x, ∑ y, (if x ≠ y then F x y else 0) = ∑ x, ∑ y, F x y - ∑ x, F x x := by
  have h : ∀ x y, (if x ≠ y then F x y else 0) = F x y - (if x = y then F x y else 0) := by
    intro x y; by_cases hxy : x = y <;> simp [hxy]
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma gs1_symm {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ x y, f x y = f y x) :
    ∑ x, ∑ y, (if x ≠ y then f x y else 0) = 2 * ∑ x, ∑ y, (if x < y then f x y else 0) := by
  have h1 : ∀ x y, (if x ≠ y then f x y else 0)
      = (if x < y then f x y else 0) + (if y < x then f y x else 0) := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le, hf x y]
  simp_rw [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if y < x then f y x else 0)]
  ring

theorem solution (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (E : Finset (Fin a × Fin b))
    (hm : 2 * ((a : ℝ) * Real.sqrt b + (b : ℝ) * Real.sqrt a) ≤ (E.card : ℝ)) :
    (E.card : ℝ) ^ 4 / (32 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2) ≤
      ((GeneralizedSortingFourCycles.Sorting.fourCycles E).card : ℝ) := by
  classical
  set A : Fin a → Fin b → ℝ := fun u v => if (u, v) ∈ E then 1 else 0 with hA
  have hA2 : ∀ u v, A u v * A u v = A u v := by
    intro u v; simp only [hA]; split_ifs <;> norm_num
  set m : ℝ := (E.card : ℝ) with hmdef
  have hm_eq : m = ∑ u, ∑ v, A u v := by
    rw [← Fintype.sum_prod_type']
    simp [hA, Finset.sum_ite_mem, hmdef]
  set c : Fin a → Fin a → ℝ := fun u u' => ∑ v, A u v * A u' v with hc
  set D : ℝ := ∑ v, (∑ u, A u v) ^ 2 with hD
  set g : Fin a → Fin a → ℝ := fun u u' => if u ≠ u' then c u u' else 0 with hg
  -- first moment of the off-diagonal codegrees
  have hG1 : ∑ u, ∑ u', g u u' = D - m := by
    simp only [hg]
    rw [gs1_offdiag, hm_eq]
    congr 1
    · simp only [hc, hD, sq, Finset.sum_mul_sum]
      simp_rw [Finset.sum_comm (s := (univ : Finset (Fin b)))]
    · show ∑ x, ∑ v, A x v * A x v = _
      simp_rw [hA2]
  have hG2 : (∑ u, ∑ u', g u u') ^ 2 ≤ (a : ℝ) ^ 2 * ∑ u, ∑ u', g u u' ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin a × Fin a)))
      (f := fun p => g p.1 p.2)
    simpa [Fintype.sum_prod_type, sq] using this
  have hCS : m ^ 2 ≤ (b : ℝ) * D := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin b)))
      (f := fun v => ∑ u, A u v)
    have hm' : m = ∑ v, ∑ u, A u v := by rw [hm_eq, Finset.sum_comm]
    simpa [hm', hD] using this
  set H : Fin a → Fin a → Fin b → Fin b → ℝ :=
    fun u u' v v' => A u v * A u' v * (A u v' * A u' v') with hH
  have hgg : ∀ u u', g u u' ^ 2 - g u u'
      = if u ≠ u' then ∑ v, ∑ v', (if v ≠ v' then H u u' v v' else 0) else 0 := by
    intro u u'
    simp only [hg]
    split_ifs with h
    · rw [gs1_offdiag]
      simp only [hc, hH, sq, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show A u v * A u' v * (A u v * A u' v) = (A u v * A u v) * (A u' v * A u' v) by ring,
        hA2, hA2]
    · simp
  have hF : ∀ u u', ∑ v, ∑ v', (if v ≠ v' then H u u' v v' else 0)
      = 2 * ∑ v, ∑ v', (if v < v' then H u u' v v' else 0) :=
    fun u u' => gs1_symm _ (fun v v' => by simp only [hH]; ring)
  have hcard : (((GeneralizedSortingFourCycles.Sorting.fourCycles E).card : ℕ) : ℝ)
      = ∑ u, ∑ u', if u < u' then ∑ v, ∑ v', (if v < v' then H u u' v v' else 0) else 0 := by
    simp only [GeneralizedSortingFourCycles.Sorting.fourCycles]
    rw [Finset.natCast_card_filter]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    by_cases h1 : u < u'
    · simp only [h1, if_true, true_and]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
      by_cases h2 : v < v'
      · simp only [h2, if_true, true_and, hH, hA]
        by_cases e1 : (u, v) ∈ E <;> by_cases e2 : (u, v') ∈ E <;>
          by_cases e3 : (u', v) ∈ E <;> by_cases e4 : (u', v') ∈ E <;> simp [e1, e2, e3, e4]
      · simp [h2]
    · simp [h1]
  have h4 : ∑ u, ∑ u', g u u' ^ 2 - ∑ u, ∑ u', g u u'
      = 4 * (((GeneralizedSortingFourCycles.Sorting.fourCycles E).card : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hgg, hF]
    rw [gs1_symm _ (fun u u' => ?_), hcard, Finset.mul_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      split_ifs <;> ring
    · congr 1
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
      simp only [hH]; split_ifs <;> ring
  -- final algebra
  set G1 := ∑ u, ∑ u', g u u'
  set G2 := ∑ u, ∑ u', g u u' ^ 2
  set C := (((GeneralizedSortingFourCycles.Sorting.fourCycles E).card : ℕ) : ℝ)
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hsa : 1 ≤ Real.sqrt a := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ a)
  have hsb0 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  have hsb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hbpos.le
  have hm1 : 2 * (a : ℝ) * Real.sqrt b ≤ m := by nlinarith
  have hm2 : 2 * (b : ℝ) ≤ m := by nlinarith
  have hmsq : 4 * (a : ℝ) ^ 2 * b ≤ m ^ 2 := by
    nlinarith [mul_le_mul hm1 hm1 (by positivity) (by linarith)]
  have hD2 : 2 * m ≤ D := by nlinarith
  have hbG : m ^ 2 ≤ 2 * b * G1 := by nlinarith
  have hG1a : 2 * (a : ℝ) ^ 2 ≤ G1 := by nlinarith
  have hC1 : G1 ^ 2 ≤ 2 * (a : ℝ) ^ 2 * (4 * C) := by nlinarith
  have hC2 : m ^ 4 ≤ 4 * (b : ℝ) ^ 2 * G1 ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith
