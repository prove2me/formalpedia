-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_yao_golden_best_response
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:11:24.804686+00:00
-- url     : https://prove2.me/submissions/cfe8a194-17dd-461b-8110-b9850c745c41

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

lemma wavg_eq (a b θ₁ θ₂ v : ℝ) (h : a + b ≠ 0) (h' : a * θ₁ + b * θ₂ = v * (a + b)) :
    wavg a b θ₁ θ₂ = v := by
  unfold wavg; rw [div_eq_iff h]; linarith

lemma wavg_zero_right (a θ₁ θ₂ : ℝ) (h : a ≠ 0) : wavg a 0 θ₁ θ₂ = θ₁ := by
  unfold wavg; simp only [add_zero, zero_add, mul_zero, zero_mul]; field_simp

lemma wavg_zero_left (b θ₁ θ₂ : ℝ) (h : b ≠ 0) : wavg 0 b θ₁ θ₂ = θ₂ := by
  unfold wavg; simp only [add_zero, zero_add, mul_zero, zero_mul]; field_simp

/-- The aggregator's best response `f*` to the adversary of Theorem 5.1 (Table 5) attains the Yao
average `(5√5 − 11)/8`. -/
theorem binRegret_yao_golden_best_response :
    let f : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if x₁ = (3 - Real.sqrt 5) / 4 ∧ x₂ = (3 - Real.sqrt 5) / 4 then Real.sqrt 5 / 2 - 1
      else if x₁ = (1 + Real.sqrt 5) / 4 ∧ x₂ = (1 + Real.sqrt 5) / 4 then 2 - Real.sqrt 5 / 2
      else 1 / 2
    (binRegret f ((3 - Real.sqrt 5) / 4) 1 ((3 - Real.sqrt 5) / 2) ((3 - Real.sqrt 5) / 4) 1
          ((3 - Real.sqrt 5) / 4) 1 +
        binRegret f 0 ((1 + Real.sqrt 5) / 4) ((Real.sqrt 5 - 1) / 2) 0 ((1 + Real.sqrt 5) / 4)
          0 ((1 + Real.sqrt 5) / 4)) / 2 = (5 * Real.sqrt 5 - 11) / 8 := by
  intro f
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  set r := Real.sqrt 5 with hr
  have h5 : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < r := by nlinarith [Real.sqrt_nonneg 5]
  have h3 : r < 3 := by nlinarith [Real.sqrt_nonneg 5]
  simp only [mul_one, mul_zero, sub_zero, sub_self, add_zero, zero_add]
  have p1 : (0:ℝ) < (3 - r) / 4 := by linarith
  have p2 : (0:ℝ) < 1 - (3 - r) / 2 := by linarith
  have p3 : (0:ℝ) < 1 - (3 - r) / 4 := by linarith
  have p4 : (0:ℝ) < (r - 1) / 2 := by linarith
  have p5 : (0:ℝ) < (1 + r) / 4 := by linarith
  have p6 : (0:ℝ) < 1 - (1 + r) / 4 := by linarith
  have e0 : wavg ((1 - (3 - r) / 2) * ((3 - r) / 4)) ((3 - r) / 2) ((3 - r) / 4) (1) = (1 + r) / 4 := by
    apply wavg_eq
    · have : (1 - (3 - r) / 2) * ((3 - r) / 4) + ((3 - r) / 2) = 1/2 := by linear_combination (-1/8) * h5
      rw [this]; apply ne_of_gt; linarith
    · linear_combination (r/16 - 3/16) * h5
  have e1 : wavg ((1 - (3 - r) / 2) * ((3 - r) / 4) * ((3 - r) / 4)) ((3 - r) / 2) ((3 - r) / 4) (1) = 15/4 - 5*r/4 := by
    apply wavg_eq
    · have : (1 - (3 - r) / 2) * ((3 - r) / 4) * ((3 - r) / 4) + ((3 - r) / 2) = r/8 + 1/8 := by linear_combination (r/32 - 7/32) * h5
      rw [this]; apply ne_of_gt; linarith
    · linear_combination (r^2/32 - 5*r/16 + 21/32) * h5
  have e2 : wavg (1 - (r - 1) / 2) ((r - 1) / 2 * (1 - (1 + r) / 4)) (0) ((1 + r) / 4) = (3 - r) / 4 := by
    apply wavg_eq
    · have : 1 - (r - 1) / 2 + ((r - 1) / 2 * (1 - (1 + r) / 4)) = 1/2 := by linear_combination (-1/8) * h5
      rw [this]; apply ne_of_gt; linarith
    · linear_combination (3/16 - r/16) * h5
  have e3 : wavg (1 - (r - 1) / 2) ((r - 1) / 2 * (1 - (1 + r) / 4) * (1 - (1 + r) / 4)) (0) ((1 + r) / 4) = -11/4 + 5*r/4 := by
    apply wavg_eq
    · have : 1 - (r - 1) / 2 + ((r - 1) / 2 * (1 - (1 + r) / 4) * (1 - (1 + r) / 4)) = r/8 + 1/8 := by linear_combination (r/32 - 7/32) * h5
      rw [this]; apply ne_of_gt; linarith
    · linear_combination (-r^2/32 + 5*r/16 - 21/32) * h5
  rw [e0, e1, e2, e3]
  rw [wavg_zero_right _ _ _ (mul_pos p2 p3).ne', wavg_zero_right _ _ _ (mul_pos (mul_pos p2 p1) p3).ne',
    wavg_zero_right _ _ _ (mul_pos (mul_pos p2 p3) p1).ne', wavg_zero_right _ _ _ (mul_pos (mul_pos p2 p3) p3).ne',
    wavg_zero_left _ _ _ (mul_pos p4 p5).ne', wavg_zero_left _ _ _ (mul_pos (mul_pos p4 p5) p5).ne',
    wavg_zero_left _ _ _ (mul_pos (mul_pos p4 p5) p6).ne', wavg_zero_left _ _ _ (mul_pos (mul_pos p4 p6) p5).ne']
  have hne : (1 + r) / 4 ≠ (3 - r) / 4 := by intro h; linarith
  have va : f ((1 + r) / 4) ((1 + r) / 4) = 2 - r / 2 := by
    simp only [f]; rw [if_neg (fun h => hne h.1), if_pos ⟨rfl, rfl⟩]
  have vb : f ((1 + r) / 4) ((3 - r) / 4) = 1 / 2 := by
    simp only [f]; rw [if_neg (fun h => hne h.1), if_neg (fun h => hne h.2.symm)]
  have vc : f ((3 - r) / 4) ((1 + r) / 4) = 1 / 2 := by
    simp only [f]; rw [if_neg (fun h => hne h.2), if_neg (fun h => hne h.1.symm)]
  have vd : f ((3 - r) / 4) ((3 - r) / 4) = (r - 2) / 2 := by
    simp only [f]; rw [if_pos ⟨rfl, rfl⟩]; ring
  generalize ea : f ((1 + r) / 4) ((1 + r) / 4) = a at va
  generalize eb : f ((1 + r) / 4) ((3 - r) / 4) = b at vb
  generalize ec : f ((3 - r) / 4) ((1 + r) / 4) = c at vc
  generalize ed : f ((3 - r) / 4) ((3 - r) / 4) = d at vd
  have key : ((((1 - (3 - r) / 2) * ((3 - r) / 4) * ((3 - r) / 4) + (3 - r) / 2) * (a - (15/4 - 5*r/4)) ^ 2 + (1 - (3 - r) / 2) * ((3 - r) / 4) * (1 - (3 - r) / 4) * (b - ((3 - r) / 4)) ^ 2 + ((1 - (3 - r) / 2) * (1 - (3 - r) / 4) * ((3 - r) / 4) * (c - ((3 - r) / 4)) ^ 2 + (1 - (3 - r) / 2) * (1 - (3 - r) / 4) * (1 - (3 - r) / 4) * (d - ((3 - r) / 4)) ^ 2)) + ((r - 1) / 2 * ((1 + r) / 4) * ((1 + r) / 4) * (a - ((1 + r) / 4)) ^ 2 + (r - 1) / 2 * ((1 + r) / 4) * (1 - (1 + r) / 4) * (b - ((1 + r) / 4)) ^ 2 + ((r - 1) / 2 * (1 - (1 + r) / 4) * ((1 + r) / 4) * (c - ((1 + r) / 4)) ^ 2 + (1 - (r - 1) / 2 + (r - 1) / 2 * (1 - (1 + r) / 4) * (1 - (1 + r) / 4)) * (d - (-11/4 + 5*r/4)) ^ 2))) / 2 - (5 * r - 11) / 8 = ((1 + r) / 8 * (a - (2 - r / 2)) ^ 2 + (3 - r) / 8 * (b - 1 / 2) ^ 2 + (3 - r) / 8 * (c - 1 / 2) ^ 2 + (1 + r) / 8 * (d - (r - 2) / 2) ^ 2) := by
    linear_combination (a^2*r/32 - 3*a^2/32 + a*r^2/32 - 13*a*r/32 + 13*a/16 - b^2*r/32 + 3*b^2/32 + b*r/32 - 3*b/32 - c^2*r/32 + 3*c^2/32 + c*r/32 - 3*c/32 + d^2*r/32 - 3*d^2/32 - d*r^2/32 + 11*d*r/32 - 5*d/8 + 3*r^3/64 - 37*r^2/64 + 141*r/64 - 175/64) * h5
  subst va vb vc vd
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at key
  linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    let f : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if x₁ = (3 - Real.sqrt 5) / 4 ∧ x₂ = (3 - Real.sqrt 5) / 4 then Real.sqrt 5 / 2 - 1
      else if x₁ = (1 + Real.sqrt 5) / 4 ∧ x₂ = (1 + Real.sqrt 5) / 4 then 2 - Real.sqrt 5 / 2
      else 1 / 2
    (binRegret f ((3 - Real.sqrt 5) / 4) 1 ((3 - Real.sqrt 5) / 2) ((3 - Real.sqrt 5) / 4) 1
          ((3 - Real.sqrt 5) / 4) 1 +
        binRegret f 0 ((1 + Real.sqrt 5) / 4) ((Real.sqrt 5 - 1) / 2) 0 ((1 + Real.sqrt 5) / 4)
          0 ((1 + Real.sqrt 5) / 4)) / 2 = (5 * Real.sqrt 5 - 11) / 8 :=
  binRegret_yao_golden_best_response
