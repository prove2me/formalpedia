-- Prove2me | solution 1 for Noba2021.Bridges.clippedQuadraticCashIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:23.473847+00:00
-- url     : https://prove2.me/submissions/2abdcd8e-aee1-4d38-a65a-d0f04b914799

import Mathlib
open Set
set_option autoImplicit false

theorem solution (a : ℝ) (ha : 0 < a) :
    let F (u : ℝ) := if u < 0 then a*u else if a < u then a*(a-u) else u*(a-u)
    let C (u : ℝ) := min a (max 0 u)
    let L (u : ℝ) := max 0 (u-a)
    let R (u : ℝ) := max 0 (-u)
    (∀ u, F (C u) = F u + a*(L u+R u)) ∧
    (∀ x ∈ Icc 0 a, ∀ z, F x+(a-2*x)*z-min (z^2) (2*a*|z|) ≤ F (x+z)) ∧
    (∀ x ∈ Icc 0 a, 0 ≤ F x ∧ F x ≤ a^2/4) := by
  dsimp only
  constructor
  · intro u
    rcases lt_or_ge u 0 with hu | hu
    · simp [max_eq_left hu.le,min_eq_right ha.le,hu,show ¬ a < 0 by linarith,
        max_eq_left (show u-a ≤ 0 by linarith),max_eq_right (neg_nonneg.mpr hu.le)]
      done
    · rcases lt_or_ge a u with h | h
      · simp [max_eq_right hu,min_eq_left h.le,not_lt.mpr hu,h,not_lt.mpr ha.le,
          max_eq_right (sub_nonneg.mpr h.le),max_eq_left (neg_nonpos.mpr hu)]
        ring
      · simp [max_eq_right hu,min_eq_right h,not_lt.mpr hu,not_lt.mpr h,
          max_eq_left (sub_nonpos.mpr h),max_eq_left (neg_nonpos.mpr hu)]
  · constructor
    · intro x hx z
      have h₀ : ¬ x < 0 := not_lt.mpr hx.1
      have h₁ : ¬ a < x := not_lt.mpr hx.2
      rw [if_neg h₀,if_neg h₁]
      have hm (r s t : ℝ) : r-min s t = max (r-s) (r-t) := by
        rcases le_total s t with h | h
        · rw [min_eq_left h,max_eq_left (sub_le_sub_left h _)]
        · rw [min_eq_right h,max_eq_right (sub_le_sub_left h _)]
      rw [hm]
      apply max_le
      · rcases lt_or_ge (x+z) 0 with h | h
        · rw [if_pos h]
          nlinarith [sq_nonneg (x+z)]
        · rcases lt_or_ge a (x+z) with h' | h'
          · rw [if_neg h.not_gt,if_pos h']
            nlinarith [sq_nonneg (x+z-a)]
          · rw [if_neg h.not_gt,if_neg h'.not_gt]
            ring_nf
            exact le_rfl
      · rcases le_or_gt 0 z with hz | hz
        · rw [abs_of_nonneg hz,if_neg (add_nonneg hx.1 hz).not_gt]
          rcases lt_or_ge a (x+z) with ht | ht
          · rw [if_pos ht]
            have H : 0 ≤ a-x := sub_nonneg.mpr hx.2
            nlinarith [sq_nonneg (a-x),mul_nonneg hx.1 hz]
          · rw [if_neg ht.not_gt]
            have he := mul_le_mul_of_nonneg_left (show z ≤ a from by linarith [hx.1]) hz
            nlinarith [mul_nonneg ha.le hz]
        · rw [abs_of_nonpos hz.le]
          rcases lt_or_ge (x+z) 0 with ht | ht
          · rw [if_pos ht]
            nlinarith [sq_nonneg x,mul_nonneg (sub_nonneg.mpr hx.2) (neg_nonneg.mpr hz.le)]
          · rw [if_neg ht.not_gt,if_neg (show ¬ a < x+z by linarith [hx.2])]
            have he := mul_le_mul_of_nonneg_left
              (show -z ≤ a from by linarith [ht,hx.2]) (neg_nonneg.mpr hz.le)
            nlinarith [mul_nonneg ha.le (neg_nonneg.mpr hz.le)]
    · intro x hx
      rw [if_neg hx.1.not_gt, if_neg hx.2.not_gt]
      exact ⟨mul_nonneg hx.1 (sub_nonneg.mpr hx.2),by nlinarith [sq_nonneg (x-a/2)]⟩
