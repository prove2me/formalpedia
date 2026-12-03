-- Prove2me | solution 1 for ReadTwiceCount.accuracy_combination
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:54:23.065639+00:00
-- url     : https://prove2.me/submissions/c74a19ec-90ec-4ed5-8550-94cf397df470

import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators

theorem solution (n M : ℕ) (hn : 1 ≤ n) (ε εb : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεb : ε / 2 < εb ∧ εb ≤ ε) (a₀ : ℝ) (ha₀ : a₀ = εb / (8 * ((n : ℝ) + 1) ^ 2))
    (y U : ℕ → ℝ) (hy : ∀ j ∈ Finset.Icc 1 n, 1 ≤ y j)
    (hU : ∀ j ∈ Finset.Icc 1 n, 0 ≤ U j - y j ∧ U j - y j ≤ a₀ * ((j : ℝ) + 1)) :
    let Zr : ℝ := 2 ^ M * ∏ j ∈ Finset.Icc 1 n, 1 / y j
    let Zhat : ℝ := 2 ^ M * ∏ j ∈ Finset.Icc 1 n, 1 / U j
    (∀ j ∈ Finset.Icc 1 n, a₀ * ((j : ℝ) + 1) ≤ εb / (8 * ((n : ℝ) + 1)) ∧
        εb / (8 * ((n : ℝ) + 1)) ≤ εb / (8 * n)) ∧
      (∀ j ∈ Finset.Icc 1 n, y j / U j ≤ 1 ∧ y j / U j = 1 - (U j - y j) / U j ∧
        1 - εb / (8 * n) ≤ 1 - (U j - y j) / U j) ∧
      Zhat / Zr ≤ 1 ∧ (1 - εb / (8 * n)) ^ n ≤ Zhat / Zr ∧
      1 - εb / 8 ≤ (1 - εb / (8 * n)) ^ n ∧ 1 - ε ≤ 1 - εb / 8 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hnR
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hb0 : 0 < εb := by linarith [hεb.1]
  have hb1 : εb ≤ 1 := hεb.2.trans hε1
  have hd0 : (0 : ℝ) < 8 * (n : ℝ) := by positivity
  have hdp : (0 : ℝ) < 8 * ((n : ℝ) + 1) := by positivity
  have ha0 : 0 ≤ a₀ := by rw [ha₀]; positivity
  have hlocal : ∀ j ∈ Finset.Icc 1 n,
      a₀ * ((j : ℝ) + 1) ≤ εb / (8 * ((n : ℝ) + 1)) ∧
      εb / (8 * ((n : ℝ) + 1)) ≤ εb / (8 * n) := by
    intro j hj
    have hjn : (j : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hj).2
    constructor
    · calc
        a₀ * ((j : ℝ) + 1) ≤ a₀ * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) ha0
        _ = εb / (8 * ((n : ℝ) + 1)) := by
          rw [ha₀]
          field_simp [ne_of_gt hnp]
          <;> ring
    · apply (div_le_div_iff₀ hdp hd0).2
      nlinarith
  have hUone : ∀ j ∈ Finset.Icc 1 n, 1 ≤ U j := by
    intro j hj
    linarith [(hy j hj), (hU j hj).1]
  have hUpos : ∀ j ∈ Finset.Icc 1 n, 0 < U j := by
    intro j hj
    linarith [hUone j hj]
  have hc0 : 0 ≤ εb / (8 * (n : ℝ)) := by positivity
  have hc1 : εb / (8 * (n : ℝ)) ≤ 1 := by
    apply (div_le_one hd0).2
    linarith
  have hbase : 0 ≤ 1 - εb / (8 * (n : ℝ)) := by linarith
  have heach : ∀ j ∈ Finset.Icc 1 n,
      y j / U j ≤ 1 ∧ y j / U j = 1 - (U j - y j) / U j ∧
      1 - εb / (8 * n) ≤ 1 - (U j - y j) / U j := by
    intro j hj
    have hup := hUpos j hj
    have hgap : U j - y j ≤ εb / (8 * n) :=
      ((hU j hj).2.trans (hlocal j hj).1).trans (hlocal j hj).2
    have hfrac : (U j - y j) / U j ≤ εb / (8 * n) := by
      apply (div_le_iff₀ hup).2
      exact hgap.trans (le_mul_of_one_le_right hc0 (hUone j hj))
    refine ⟨?_, ?_, ?_⟩
    · apply (div_le_one hup).2
      linarith [(hU j hj).1]
    · field_simp [ne_of_gt hup]
      <;> ring
    · linarith
  have hratio :
      (2 ^ M * ∏ j ∈ Finset.Icc 1 n, 1 / U j) /
          (2 ^ M * ∏ j ∈ Finset.Icc 1 n, 1 / y j) =
        ∏ j ∈ Finset.Icc 1 n, y j / U j := by
    rw [mul_div_mul_left _ _ (pow_ne_zero M (by norm_num : (2 : ℝ) ≠ 0))]
    simp only [one_div, Finset.prod_inv_distrib, inv_div_inv]
    exact (Finset.prod_div_distrib y U (s := Finset.Icc 1 n)).symm
  dsimp only
  refine ⟨hlocal, heach, ?_, ?_, ?_, ?_⟩
  · rw [hratio]
    exact Finset.prod_le_one
      (fun j hj => div_nonneg (le_trans zero_le_one (hy j hj)) (le_of_lt (hUpos j hj)))
      (fun j hj => (heach j hj).1)
  · rw [hratio]
    calc
      (1 - εb / (8 * (n : ℝ))) ^ n =
          ∏ _j ∈ Finset.Icc 1 n, (1 - εb / (8 * (n : ℝ))) := by simp
      _ ≤ ∏ j ∈ Finset.Icc 1 n, y j / U j := by
        apply Finset.prod_le_prod (fun _ _ => hbase)
        intro j hj
        rw [(heach j hj).2.1]
        exact (heach j hj).2.2
  · have hnc : (n : ℝ) * (εb / (8 * (n : ℝ))) = εb / 8 := by
      field_simp [ne_of_gt hn0]
      <;> ring
    calc
      1 - εb / 8 = 1 + (n : ℝ) * (-(εb / (8 * (n : ℝ)))) := by
        rw [mul_neg, hnc]
        ring
      _ ≤ (1 + -(εb / (8 * (n : ℝ)))) ^ n :=
        one_add_mul_le_pow (by linarith) n
      _ = (1 - εb / (8 * (n : ℝ))) ^ n := rfl
  · linarith [hεb.2]
