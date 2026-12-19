-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_lehmer_mean_neg_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:01:46.192169+00:00
-- url     : https://prove2.me/submissions/dd5772d8-3fb3-41cf-ad36-96f9b2299435

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_7b.hex_c5.Thm_PriorAgnosticAgg_RegGen_lehmer_half_arith_sandwich

universe u

namespace PriorAgnosticAgg
namespace LehCor

/-- Lehmer means are nondecreasing in the exponent. -/
lemma mono {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hpq : p ≤ q) :
    (a ^ p + b ^ p) / (a ^ (p - 1) + b ^ (p - 1)) ≤ (a ^ q + b ^ q) / (a ^ (q - 1) + b ^ (q - 1)) := by
  have hr : 0 ≤ q - p := by linarith
  have ea1 : a ^ p = a ^ (p - 1) * a := by
    rw [← Real.rpow_add_one ha.ne']; congr 1; ring
  have eb1 : b ^ p = b ^ (p - 1) * b := by
    rw [← Real.rpow_add_one hb.ne']; congr 1; ring
  have ea2 : a ^ q = a ^ (p - 1) * a * a ^ (q - p) := by
    rw [← Real.rpow_add_one ha.ne', ← Real.rpow_add ha]; congr 1; ring
  have eb2 : b ^ q = b ^ (p - 1) * b * b ^ (q - p) := by
    rw [← Real.rpow_add_one hb.ne', ← Real.rpow_add hb]; congr 1; ring
  have ea3 : a ^ (q - 1) = a ^ (p - 1) * a ^ (q - p) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  have eb3 : b ^ (q - 1) = b ^ (p - 1) * b ^ (q - p) := by
    rw [← Real.rpow_add hb]; congr 1; ring
  rw [ea1, eb1, ea2, eb2, ea3, eb3]
  set A1 := a ^ (p - 1) with hA1
  set B1 := b ^ (p - 1) with hB1
  set Ar := a ^ (q - p) with hAr
  set Br := b ^ (q - p) with hBr
  have hA1p : 0 < A1 := Real.rpow_pos_of_pos ha _
  have hB1p : 0 < B1 := Real.rpow_pos_of_pos hb _
  have hArp : 0 < Ar := Real.rpow_pos_of_pos ha _
  have hBrp : 0 < Br := Real.rpow_pos_of_pos hb _
  have hprod : 0 ≤ (a - b) * (Ar - Br) := by
    rcases le_total a b with h | h
    · have : Ar ≤ Br := Real.rpow_le_rpow ha.le h hr
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : Br ≤ Ar := Real.rpow_le_rpow hb.le h hr
      exact mul_nonneg (by linarith) (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hA1p.le hB1p.le) hprod]

lemma at_one {a b : ℝ} :
    (a ^ (1:ℝ) + b ^ (1:ℝ)) / (a ^ ((1:ℝ) - 1) + b ^ ((1:ℝ) - 1)) = (a + b) / 2 := by
  rw [show (1:ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.rpow_zero, Real.rpow_one, Real.rpow_one]
  norm_num

lemma at_neg_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a ^ (-1/2:ℝ) + b ^ (-1/2:ℝ)) / (a ^ ((-1/2:ℝ) - 1) + b ^ ((-1/2:ℝ) - 1))
      = a * b / (a + b - Real.sqrt (a * b)) := by
  have hs : a ^ (-1/2:ℝ) = (Real.sqrt a)⁻¹ := by
    rw [show (-1/2:ℝ) = -(1/2) by norm_num, Real.rpow_neg ha.le, Real.sqrt_eq_rpow]
  have ht : b ^ (-1/2:ℝ) = (Real.sqrt b)⁻¹ := by
    rw [show (-1/2:ℝ) = -(1/2) by norm_num, Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
  rw [Real.rpow_sub_one ha.ne', Real.rpow_sub_one hb.ne', hs, ht, Real.sqrt_mul ha.le]
  have s0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have t0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have sa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have tb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  set s := Real.sqrt a
  set t := Real.sqrt b
  rw [← sa, ← tb]
  have hD : 0 < s ^ 2 + t ^ 2 - s * t := by nlinarith [sq_nonneg (s - t), mul_pos s0 t0]
  have hD' : s ^ 2 + t ^ 2 - s * t ≠ 0 := hD.ne'
  have hE : 0 < s ^ 3 + t ^ 3 := by positivity
  field_simp
  ring

end LehCor

/-- **Lehmer means `L_p` with `-1/2 ≤ p ≤ 1` are general-minimax.** -/
theorem RegGen_lehmer_mean_neg_half_aux (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    p ≥ -1/2 → p ≤ 1 → RegGen.{u} L = ((1 / 4 : ℝ) : EReal) := by
  intro L hp0 hp1
  have hnp : ¬ 1 < p := not_lt.2 hp1
  refine RegGen_lehmer_half_arith_sandwich.{u} L ?_ ?_
  · have hS : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd)
    have hM : Measurable fun z : ℝ × ℝ =>
        (z.1 ^ p + z.2 ^ p) / (z.1 ^ (p - 1) + z.2 ^ (p - 1)) := by fun_prop
    have hE : Measurable fun z : ℝ × ℝ =>
        if 1 < p then max z.1 z.2 else if p = 1 then (z.1 + z.2) / 2 else 0 := by
      by_cases h1 : 1 < p
      · simp only [if_pos h1]; fun_prop
      · simp only [if_neg h1]
        by_cases h2 : p = 1
        · simp only [if_pos h2]; fun_prop
        · simp only [if_neg h2]; fun_prop
    exact Measurable.ite hS hM hE
  · intro a ha b hb
    show a * b / (a + b - Real.sqrt (a * b)) ≤ L a b ∧ L a b ≤ (a + b) / 2
    by_cases hpos : 0 < a ∧ 0 < b
    · have hL : L a b = (a ^ p + b ^ p) / (a ^ (p - 1) + b ^ (p - 1)) := by
        show (if 0 < a ∧ 0 < b then _ else _) = _; rw [if_pos hpos]
      rw [hL]
      constructor
      · rw [← LehCor.at_neg_half hpos.1 hpos.2]; exact LehCor.mono hpos.1 hpos.2 hp0
      · rw [← LehCor.at_one (a := a) (b := b)]; exact LehCor.mono hpos.1 hpos.2 hp1
    · have hab : a * b = 0 := by
        rcases not_and_or.1 hpos with h' | h'
        · rw [show a = 0 by linarith [ha.1, not_lt.1 h'], zero_mul]
        · rw [show b = 0 by linarith [hb.1, not_lt.1 h'], mul_zero]
      have hH : a * b / (a + b - Real.sqrt (a * b)) = 0 := by rw [hab, zero_div]
      have hL : L a b = if p = 1 then (a + b) / 2 else 0 := by
        show (if 0 < a ∧ 0 < b then _ else _) = _; rw [if_neg hpos, if_neg hnp]
      rw [hH, hL]
      split_ifs <;> constructor <;> linarith [ha.1, hb.1]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    p ≥ -1/2 → p ≤ 1 → RegGen.{u} L = ((1 / 4 : ℝ) : EReal) :=
  RegGen_lehmer_mean_neg_half_aux.{u} p
