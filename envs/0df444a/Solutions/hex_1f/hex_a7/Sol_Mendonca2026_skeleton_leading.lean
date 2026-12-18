-- Prove2me | solution 1 for Mendonca2026.skeleton_leading
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:54:33.599485+00:00
-- url     : https://prove2.me/submissions/fa2fc0ed-16c4-497d-b75f-0273bdca2a87

import Theorems.hex_8c.hex_bc.Thm_Mendonca2026_thm_arity
import Mathlib

open Mendonca2026 Polynomial Finset

private lemma poly_bound (P : ℚ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → |((P.eval (N : ℚ) : ℚ) : ℝ)| ≤ K * (N : ℝ)^d := by
  refine ⟨∑ i ∈ range (d+1), |(P.coeff i : ℝ)|, by positivity, ?_⟩
  intro N hN
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  rw [eval_eq_sum_range' (show P.natDegree < d+1 by omega),sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_pow,abs_of_nonneg (show (0 : ℝ) ≤ N from Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)

theorem solution (q j : ℕ) (hq : 2 ≤ q) (hj : 2 ≤ j) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(A q N j : ℝ) - (zigzag (j - 1) : ℝ) * ((N - 1).choose (j - 1) : ℝ)| ≤ K * (N : ℝ) ^ (j - 2) := by
  obtain ⟨P,hp,hc,he,_⟩ := thm_arity q j hq (by omega)
  let m := j-1
  let U := (descPochhammer ℚ m).comp (X - C 1)
  have hu : U.natDegree = m := by rw [show U = _ from rfl,natDegree_comp,descPochhammer_natDegree,natDegree_X_sub_C,mul_one]
  have cu : U.coeff m = 1 := by
    have H : U.Monic := (monic_descPochhammer ℚ m).comp_X_sub_C 1
    exact (congrArg U.coeff hu.symm).trans H.leadingCoeff
  let R := P - C P.leadingCoeff * U
  have hr : R.natDegree ≤ j-2 := by
    have h : R.natDegree ≤ m := (natDegree_sub_le _ _).trans (max_le hp.le
      ((natDegree_C_mul_le _ _).trans hu.le))
    have e : R.coeff m = 0 := by
      rw [show R = _ from rfl,coeff_sub,coeff_C_mul,cu,mul_one,leadingCoeff,hp,sub_self]
    have := natDegree_le_pred h e
    unfold m at this; omega
  let err (N : ℕ) := |(A q N j : ℝ) - (zigzag m : ℝ) * ((N-1).choose m : ℝ)|
  obtain ⟨K,hK,H⟩ := poly_bound R (j-2) hr
  let B := ∑ n ∈ range j, err n
  have hn (n : ℕ) : 0 ≤ err n := abs_nonneg _
  have hB : 0 ≤ B := sum_nonneg (fun n _ => hn n)
  refine ⟨K+B,fun N hN => ?_⟩
  change err N ≤ _
  rw [add_mul]
  have hpw : (0 : ℝ) ≤ (N : ℝ) ^ (j-2) := pow_nonneg (Nat.cast_nonneg _) _
  by_cases hs : N < j
  · have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
    exact (single_le_sum (f := err) (fun n _ => hn n) (mem_range.mpr hs)).trans
      ((le_mul_of_one_le_right hB (one_le_pow₀ h1)).trans (le_add_of_nonneg_left (mul_nonneg hK hpw)))
  have ht : j < q^N := (le_of_not_gt hs).trans_lt (Nat.lt_pow_self (by omega))
  have e : R.eval (N : ℚ) = (A q N j : ℚ) - (zigzag m : ℚ) * (N-1).choose m := by
    have hfac : (m.factorial : ℚ) ≠ 0 := by positivity
    unfold R U
    rw [eval_sub,← he N ht,eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_C,
      ← Nat.cast_one (R := ℚ),← Nat.cast_sub hN,descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,hc]
    change _ - (zigzag m : ℚ) / m.factorial * _ = _
    field_simp
  have E : err N = |((R.eval (N : ℚ) : ℚ) : ℝ)| := by rw [e]; unfold err; push_cast; rfl
  rw [E]
  exact (H N hN).trans (le_add_of_nonneg_right (mul_nonneg hB hpw))
