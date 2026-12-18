-- Prove2me | solution 1 for PriorAgnosticAgg.table5_same_marginals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:16:41.348602+00:00
-- url     : https://prove2.me/submissions/938eb3ed-be35-469f-ae0f-c3a50d1b5741

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

/-- Eqn. (9) of the proof of Theorem 5.1: the two Table 5 structures induce the same marginal forecast
distribution (reports `x_L = (3-√5)/4` and `x_H = (1+√5)/4`, each with probability `1/2`) and the
same prior mean `1/2`. -/
theorem table5_same_marginals :
    let r := Real.sqrt 5
    -- structure A: Θ_A = {(3-√5)/4, 1}, Pr[θ = 1] = (3-√5)/2, Pr[s_H | θ₁] = (3-√5)/4, Pr[s_H | θ₂] = 1
    (1 - (3 - r) / 2) * ((3 - r) / 4) + (3 - r) / 2 * 1 = 1 / 2 ∧
    wavg ((1 - (3 - r) / 2) * ((3 - r) / 4)) ((3 - r) / 2 * 1) ((3 - r) / 4) 1 = (1 + r) / 4 ∧
    wavg ((1 - (3 - r) / 2) * (1 - (3 - r) / 4)) ((3 - r) / 2 * (1 - 1)) ((3 - r) / 4) 1 = (3 - r) / 4 ∧
    -- structure B: Θ_B = {0, (1+√5)/4}, Pr[θ = θ₂] = (√5-1)/2, Pr[s_H | θ₁] = 0, Pr[s_H | θ₂] = (1+√5)/4
    (1 - (r - 1) / 2) * 0 + (r - 1) / 2 * ((1 + r) / 4) = 1 / 2 ∧
    wavg ((1 - (r - 1) / 2) * 0) ((r - 1) / 2 * ((1 + r) / 4)) 0 ((1 + r) / 4) = (1 + r) / 4 ∧
    wavg ((1 - (r - 1) / 2) * (1 - 0)) ((r - 1) / 2 * (1 - (1 + r) / 4)) 0 ((1 + r) / 4) = (3 - r) / 4 ∧
    -- prior means
    (1 - (3 - r) / 2) * ((3 - r) / 4) + (3 - r) / 2 * 1 = 1 / 2 ∧
    (1 - (r - 1) / 2) * 0 + (r - 1) / 2 * ((1 + r) / 4) = 1 / 2 := by
  intro r
  have h5 : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < r := by nlinarith [Real.sqrt_nonneg 5]
  have h3 : r < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have pA : (1 - (3 - r) / 2) * ((3 - r) / 4) + (3 - r) / 2 * 1 = 1 / 2 := by
    linear_combination (-1/8) * h5
  have pB : (1 - (r - 1) / 2) * 0 + (r - 1) / 2 * ((1 + r) / 4) = 1 / 2 := by
    linear_combination (1/8) * h5
  refine ⟨pA, ?_, ?_, pB, ?_, ?_, pA, pB⟩
  · unfold wavg
    rw [div_eq_iff (by nlinarith)]
    linear_combination (r/16 - 3/16) * h5
  · unfold wavg
    have : (3 - r) / 2 * (1 - 1) = 0 := by ring
    rw [this, add_zero, zero_mul, add_zero]
    have hp : (1 - (3 - r) / 2) * (1 - (3 - r) / 4) ≠ 0 := by
      apply mul_ne_zero <;> intro h <;> nlinarith
    have e1 : (2 - (3 - r)) ≠ 0 := by intro h; nlinarith
    have e2 : (4 - (3 - r)) ≠ 0 := by intro h; nlinarith
    field_simp
  · unfold wavg
    have : (1 - (r - 1) / 2) * 0 = 0 := by ring
    rw [this, zero_add, zero_mul, zero_add]
    have hp : (r - 1) / 2 * ((1 + r) / 4) ≠ 0 := by
      apply mul_ne_zero <;> intro h <;> nlinarith
    have e1 : r - 1 ≠ 0 := by intro h; nlinarith
    field_simp
  · unfold wavg
    rw [div_eq_iff (by nlinarith)]
    linear_combination (3/16 - r/16) * h5

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    let r := Real.sqrt 5
    -- structure A: Θ_A = {(3-√5)/4, 1}, Pr[θ = 1] = (3-√5)/2, Pr[s_H | θ₁] = (3-√5)/4, Pr[s_H | θ₂] = 1
    (1 - (3 - r) / 2) * ((3 - r) / 4) + (3 - r) / 2 * 1 = 1 / 2 ∧
    wavg ((1 - (3 - r) / 2) * ((3 - r) / 4)) ((3 - r) / 2 * 1) ((3 - r) / 4) 1 = (1 + r) / 4 ∧
    wavg ((1 - (3 - r) / 2) * (1 - (3 - r) / 4)) ((3 - r) / 2 * (1 - 1)) ((3 - r) / 4) 1 = (3 - r) / 4 ∧
    -- structure B: Θ_B = {0, (1+√5)/4}, Pr[θ = θ₂] = (√5-1)/2, Pr[s_H | θ₁] = 0, Pr[s_H | θ₂] = (1+√5)/4
    (1 - (r - 1) / 2) * 0 + (r - 1) / 2 * ((1 + r) / 4) = 1 / 2 ∧
    wavg ((1 - (r - 1) / 2) * 0) ((r - 1) / 2 * ((1 + r) / 4)) 0 ((1 + r) / 4) = (1 + r) / 4 ∧
    wavg ((1 - (r - 1) / 2) * (1 - 0)) ((r - 1) / 2 * (1 - (1 + r) / 4)) 0 ((1 + r) / 4) = (3 - r) / 4 ∧
    -- prior means
    (1 - (3 - r) / 2) * ((3 - r) / 4) + (3 - r) / 2 * 1 = 1 / 2 ∧
    (1 - (r - 1) / 2) * 0 + (r - 1) / 2 * ((1 + r) / 4) = 1 / 2 :=
  table5_same_marginals
