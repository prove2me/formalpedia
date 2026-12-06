-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.constructAppellFromMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:26:06.279574+00:00
-- url     : https://prove2.me/submissions/7f9df7ba-aa45-47b3-98f9-970fd84cc8b1

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_9e.hex_45.Thm_Kyprianou_Ch09_stageC_result_9_10_monic

set_option autoImplicit false
open MeasureTheory Filter Polynomial
open scoped BigOperators

private noncomputable def primitive (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ p.support, monomial (i+1) (p.coeff i / ((i : ℝ) + 1))

private theorem derivative_primitive (p : Polynomial ℝ) : (primitive p).derivative = p := by
  unfold primitive
  rw [derivative_sum]
  conv_rhs => rw [p.as_sum_support]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity : (i : ℝ) + 1 ≠ 0)]

/-- Construct the finite-order Appell family by a centred antiderivative at
each new degree. The input may have an AE-measurable version under the measure. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hy : AEMeasurable Y P) (hpos : ∀ᵐ w ∂P, 0 ≤ Y w)
    (hMoment : Integrable (fun w => Y w ^ n) P) :
    ∃ Q : ℕ → Polynomial ℝ, Kyprianou.Ch09.B1.AppellPolynomialFamily P Y n Q := by
  have hpow (j : ℕ) (hj : j ≤ n) : Integrable (fun w => Y w ^ j) P := by
    apply ((integrable_const (1 : ℝ)).add hMoment).mono' (hy.pow_const j).aestronglyMeasurable
    filter_upwards [hpos] with w hw
    rw [Real.norm_of_nonneg (pow_nonneg hw _)]
    change Y w ^ j ≤ 1 + Y w ^ n
    by_cases h : Y w ≤ 1
    · exact (pow_le_one₀ hw h).trans (le_add_of_nonneg_right (pow_nonneg hw _))
    · exact (pow_le_pow_right₀ (le_of_not_ge h) hj).trans
        (le_add_of_nonneg_left zero_le_one)
  have hEval (p : Polynomial ℝ) (hp : p.natDegree ≤ n) :
      Integrable (fun w => p.eval (Y w)) P := by
    have hn' : p.natDegree < n + 1 := Nat.lt_succ_of_le hp
    simp only [Polynomial.eval_eq_sum_range' hn']
    apply integrable_finsetSum
    intro j hj
    exact (hpow j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _
  let R := fun (k : ℕ) (p : Polynomial ℝ) => C ((k : ℝ) + 1) * primitive p
  let Q : ℕ → Polynomial ℝ := Nat.rec 1 fun k p =>
    R k p - C (∫ w, (R k p).eval (Y w) ∂P)
  have hq0 : Q 0 = 1 := rfl
  have hstep (k : ℕ) : Q (k+1) = R k (Q k) - C (∫ w, (R k (Q k)).eval (Y w) ∂P) := rfl
  have hrec (k : ℕ) : (Q (k+1)).derivative = C ((k : ℝ) + 1) * Q k := by
    rw [hstep, derivative_sub, derivative_C, sub_zero]
    simp [R, derivative_mul, derivative_primitive]
  refine ⟨Q, hq0, (fun k _ => hrec k), ?_⟩
  intro k hk hkn
  have hdeg : (Q k).natDegree = k :=
    (Kyprianou.Ch09.stageC_result_9_10_monic k Q hq0 (fun i _ => hrec i) hk).2.1
  refine ⟨hEval (Q k) (by rw [hdeg]; exact hkn), ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ((show k ≠ 0 by omega))
  let I := ∫ w, (R j (Q j)).eval (Y w) ∂P
  have hR : R j (Q j) = Q (j+1) + C I := by simp [hstep, I, sub_add_cancel]
  have hdegR : (R j (Q j)).natDegree ≤ n := by
    rw [hR]
    exact (natDegree_add_le _ _).trans (max_le (by rw [hdeg]; exact hkn) (by simp))
  have hi := hEval (R j (Q j)) hdegR
  rw [hstep]
  simp only [eval_sub, eval_C]
  rw [integral_sub hi (integrable_const I)]
  simp [I]
