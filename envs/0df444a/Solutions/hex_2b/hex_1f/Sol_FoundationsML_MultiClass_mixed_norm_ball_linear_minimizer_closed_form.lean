-- Prove2me | solution 1 for FoundationsML.MultiClass.mixed_norm_ball_linear_minimizer_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:40.858311+00:00
-- url     : https://prove2.me/submissions/4a1ae412-385f-4f3e-b4e6-658c06f3f19d

import Mathlib

open Finset

theorem solution {d c : ℕ} (hc : 1 ≤ c) (v : Fin c → EuclideanSpace ℝ (Fin d)) (hv : ∀ j, v j ≠ 0) :
    (∀ p : ℝ, 1 < p →
      let q : ℝ := p / (p - 1)
      let w : Fin c → EuclideanSpace ℝ (Fin d) := fun j =>
        (-((∑ k, ‖v k‖ ^ q) ^ (-1 / p) * ‖v j‖ ^ (q - 2))) • v j
      (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ 1 ∧
      ∑ j, inner ℝ (w j) (v j) = -(∑ j, ‖v j‖ ^ q) ^ (1 / q) ∧
      ∀ u : Fin c → EuclideanSpace ℝ (Fin d), (∑ j, ‖u j‖ ^ p) ^ (1 / p) ≤ 1 →
        ∑ j, inner ℝ (w j) (v j) ≤ ∑ j, inner ℝ (u j) (v j)) ∧
    (
      let w : Fin c → EuclideanSpace ℝ (Fin d) := fun j => (-‖v j‖⁻¹) • v j
      (∀ j, ‖w j‖ ≤ 1) ∧
      ∑ j, inner ℝ (w j) (v j) = -(∑ j, ‖v j‖) ∧
      ∀ u : Fin c → EuclideanSpace ℝ (Fin d), (∀ j, ‖u j‖ ≤ 1) →
        ∑ j, inner ℝ (w j) (v j) ≤ ∑ j, inner ℝ (u j) (v j)) ∧
    (∀ jb : Fin c, (∀ k, ‖v k‖ ≤ ‖v jb‖) → (∀ k, ‖v k‖ = ‖v jb‖ → jb ≤ k) →
      let w : Fin c → EuclideanSpace ℝ (Fin d) := fun j => if j = jb then (-‖v jb‖⁻¹) • v jb else 0
      ∑ j, ‖w j‖ ≤ 1 ∧
      ∑ j, inner ℝ (w j) (v j) = -‖v jb‖ ∧
      ∀ u : Fin c → EuclideanSpace ℝ (Fin d), ∑ j, ‖u j‖ ≤ 1 →
        ∑ j, inner ℝ (w j) (v j) ≤ ∑ j, inner ℝ (u j) (v j)) := by
  have hn : ∀ j, 0 < ‖v j‖ := fun j => norm_pos_iff.2 (hv j)
  have lowb : ∀ u : Fin c → EuclideanSpace ℝ (Fin d),
      -∑ j, ‖u j‖ * ‖v j‖ ≤ ∑ j, inner ℝ (u j) (v j) := by
    intro u
    rw [← sum_neg_distrib]
    exact sum_le_sum fun j _ => neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have hunit : ∀ j, inner ℝ ((-‖v j‖⁻¹) • v j) (v j) = -‖v j‖ := by
    intro j
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [(hn j).ne']
  have hunitn : ∀ j, ‖(-‖v j‖⁻¹) • v j‖ = 1 := by
    intro j
    rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ (hn j).ne']
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · intro w
    refine ⟨fun j => (hunitn j).le, by simp only [w, hunit, sum_neg_distrib], fun u hu => ?_⟩
    simp only [w, hunit, sum_neg_distrib]
    refine le_trans ?_ (lowb u)
    rw [neg_le_neg_iff]
    exact sum_le_sum fun j _ => by nlinarith [hu j, hn j, norm_nonneg (u j)]
  · intro jb hjb _ w
    have hsw : ∑ j, inner ℝ (w j) (v j) = -‖v jb‖ := by
      rw [sum_eq_single jb (fun j _ hj => by simp [w, hj]) (by simp)]
      simp only [w, if_pos rfl, hunit]
    refine ⟨?_, hsw, fun u hu => ?_⟩
    · rw [sum_eq_single jb (fun j _ hj => by simp [w, hj]) (by simp)]
      simp only [w, if_pos rfl, hunitn, le_rfl]
    · rw [hsw]
      refine le_trans ?_ (lowb u)
      rw [neg_le_neg_iff]
      calc ∑ j, ‖u j‖ * ‖v j‖ ≤ ∑ j, ‖u j‖ * ‖v jb‖ :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hjb j) (norm_nonneg _)
        _ = (∑ j, ‖u j‖) * ‖v jb‖ := by rw [sum_mul]
        _ ≤ 1 * ‖v jb‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
        _ = ‖v jb‖ := one_mul _
  intro p hp q w
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hq : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := by linarith
  set S := ∑ k, ‖v k‖ ^ q with hS
  have hSpos : 0 < S := by
    have : (0 : ℝ) < ‖v ⟨0, hc⟩‖ ^ q := Real.rpow_pos_of_pos (hn _) _
    exact lt_of_lt_of_le this (single_le_sum (f := fun k => ‖v k‖ ^ q)
      (fun k _ => (Real.rpow_pos_of_pos (hn k) _).le) (mem_univ _))
  have hp1 : p - 1 ≠ 0 := by linarith
  have hqp : (q - 1) * p = q := by
    simp only [q]; field_simp; ring
  have h1q : 1 / q = 1 + (-1 / p) := by
    simp only [q]; field_simp; ring
  -- norms of w
  have hnorm : ∀ j, ‖w j‖ = S ^ (-1 / p) * ‖v j‖ ^ (q - 1) := by
    intro j
    simp only [w, norm_smul, norm_neg, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), mul_assoc]
    congr 1
    rw [Real.rpow_sub (hn j), Real.rpow_sub (hn j), Real.rpow_two, Real.rpow_one]
    field_simp
  have hnormp : ∀ j, ‖w j‖ ^ p = S⁻¹ * ‖v j‖ ^ q := by
    intro j
    rw [hnorm, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hSpos.le,
      ← Real.rpow_mul (hn j).le, hqp]
    congr 1
    rw [show -1 / p * p = -1 by field_simp, Real.rpow_neg_one]
  have hinner : ∀ j, inner ℝ (w j) (v j) = -(S ^ (-1 / p) * ‖v j‖ ^ q) := by
    intro j
    simp only [w, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [neg_mul, mul_assoc]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_add (hn j)]
    norm_num
  have hsum : ∑ j, inner ℝ (w j) (v j) = -S ^ (1 / q) := by
    simp_rw [hinner, sum_neg_distrib, ← mul_sum, ← hS]
    rw [h1q, Real.rpow_add hSpos, Real.rpow_one, mul_comm]
  refine ⟨?_, hsum, fun u hu => ?_⟩
  · simp_rw [hnormp, ← mul_sum, ← hS, inv_mul_cancel₀ hSpos.ne', Real.one_rpow]
    exact le_rfl
  · rw [hsum]
    have h1 : -∑ j, ‖u j‖ * ‖v j‖ ≤ ∑ j, inner ℝ (u j) (v j) := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun j _ => neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have h2 : ∑ j, ‖u j‖ * ‖v j‖ ≤ (∑ j, ‖u j‖ ^ p) ^ (1 / p) * S ^ (1 / q) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (fun j _ => norm_nonneg _) (fun j _ => norm_nonneg _)
    have h3 : (∑ j, ‖u j‖ ^ p) ^ (1 / p) * S ^ (1 / q) ≤ S ^ (1 / q) := by
      have := Real.rpow_nonneg hSpos.le (1 / q)
      nlinarith
    linarith
