-- Prove2me | solution 1 for ArbLindbladLearn.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:49:13.107486+00:00
-- url     : https://prove2.me/submissions/4c2da5ff-4e3d-4509-b22a-d1e70f56e9cf

import Mathlib
import Definitions.hex_66.hex_b1.Def_ArbLindbladLearn_lagDeriv0

set_option autoImplicit false
open Polynomial Polynomial.Chebyshev ArbLindbladLearn
noncomputable section
namespace EndpointWeights

def weight (q i : ℕ) : ℝ :=
  eval 1 (derivative (Lagrange.basis (Finset.range (q+1)) (node q) i))

lemma sign {q i : ℕ} (hi : i ≤ q) : 0 ≤ (-1)^i * weight q i := by
  have hi' : i ∈ Finset.range (q+1) := Finset.mem_range_succ_iff.mpr hi
  rw [weight, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi',
    ← Lagrange.nodal_erase_eq_nodal_div hi', derivative_C_mul, Lagrange.derivative_nodal,
    eval_mul, eval_C, eval_finsetSum, ← mul_assoc]
  refine mul_nonneg ?_ (Finset.sum_nonneg fun j _ => ?_)
  · have hp := inv_pos.mpr (zero_lt_prod_node_sub_node hi)
    rw [mul_inv, ← inv_pow, inv_neg_one, ← Finset.prod_inv_distrib] at hp
    exact hp.le
  · rw [Lagrange.eval_nodal]
    exact Finset.prod_nonneg fun a _ => sub_nonneg.mpr (node_mem_Icc (n:=q) (i:=a)).2

lemma rescale (q i : ℕ) (R : ℝ) (hR : 0 < R) :
    lagDeriv0 q R i = weight q i * (-(2 / R)) := by
  let p := Lagrange.basis (Finset.range (q+1)) (node q) i
  have affine : HasDerivAt (fun t : ℝ => 1 - (2/R) * t) (-(2 / R)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2/R)).const_sub 1)
  have he : (fun t : ℝ => ∏ j ∈ (Finset.range (q + 1)).erase i,
      (t - chebNode q R j) / (chebNode q R i - chebNode q R j)) =
      (fun x => eval x p) ∘ (fun t : ℝ => 1 - (2/R) * t) := by
    funext t
    simp only [Function.comp_apply, p, Lagrange.basis, Lagrange.basisDivisor, eval_prod,
      eval_mul, eval_C, eval_sub, eval_X]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (t - R / 2 * (1 - node q j)) /
      (R / 2 * (1 - node q i) - R / 2 * (1 - node q j)) = _
    rw [show R / 2 * (1 - node q i) - R / 2 * (1 - node q j) =
      -(R / 2) * (node q i - node q j) by ring, div_eq_mul_inv, mul_inv]
    field_simp
    ring
  rw [lagDeriv0, he, ((p.hasDerivAt _).comp 0 affine).deriv]
  simp [weight, p]

lemma abs_weight {q i : ℕ} (hi : i ≤ q) (R : ℝ) (hR : 0 < R) :
    |lagDeriv0 q R i| = (2/R) * ((-1)^i * weight q i) := by
  rw [rescale q i R hR, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2/R)]
  conv_rhs => rw [← abs_of_nonneg (sign hi)]
  simp [abs_mul, mul_comm]

def test (q : ℕ) : ℝ[X] :=
  T ℝ q - C (1 / (2 * (q : ℝ)^2)) * ((1 + X) * derivative (T ℝ q))

lemma test_degree {q : ℕ} (hq : 0 < q) : (test q).degree < ↑(Finset.range (q+1)).card := by
  rw [Finset.card_range]
  apply lt_of_le_of_lt degree_le_natDegree
  rw [Nat.cast_lt]
  apply Nat.lt_succ_of_le
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simp
  · refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_mul_le).trans ?_
    have hx : (1 + X : ℝ[X]).natDegree ≤ 1 :=
      le_trans (natDegree_add_le _ _) (by simp)
    simp [natDegree_derivative]
    omega

lemma test_left {q : ℕ} (hq : 0 < q) : eval (node q 0) (test q) = 0 := by
  rw [node_eq_one, test, eval_sub, eval_mul, eval_C, eval_mul,
    eval_add, eval_one, eval_X, derivative_T_eval_one]
  simp
  field_simp
  ring

lemma test_rest {q i : ℕ} (hi : i ∈ Finset.Icc 1 q) :
    eval (node q i) (test q) = (-1)^i := by
  obtain ⟨hi, hiq⟩ := Finset.mem_Icc.mp hi
  have hq : q ≠ 0 := by omega
  rw [test, eval_sub, eval_T_real_node (Finset.mem_Iic.mpr hiq), eval_mul, eval_mul,
    eval_add, eval_one, eval_X]
  rcases eq_or_lt_of_le hiq with rfl | h
  · simp [node_eq_neg_one hq]
  · have hh := (isLocalExtr_T_real hq hi h).deriv_eq_zero
    rw [Polynomial.deriv] at hh
    have h0 : eval (node q i) (derivative (T ℝ q)) = 0 := hh
    simp [h0]

lemma test_derivative {q : ℕ} (hq : 0 < q) :
    eval 1 (derivative (test q)) = (4 * (q:ℝ)^2 - 1) / 6 := by
  have h₂ := iterate_derivative_T_eval_one_recurrence (R:=ℝ) q 1
  norm_num [Function.iterate_succ_apply', derivative_T_eval_one] at h₂
  rw [test, derivative_sub, derivative_C_mul, derivative_mul, derivative_add, derivative_one,
    derivative_X, zero_add, one_mul, eval_sub, derivative_T_eval_one, eval_mul, eval_C,
    eval_add, derivative_T_eval_one, eval_mul, eval_add, eval_X, eval_one]
  push_cast
  field_simp
  linarith

lemma interpolate_deriv {q : ℕ} (hq : 0 < q) :
    (∑ i ∈ Finset.Icc 1 q, (-1)^i * weight q i) = (4 * (q:ℝ)^2 - 1) / 6 := by
  rw [← test_derivative hq]
  have he := Lagrange.eq_interpolate (strictAntiOn_node q).injOn (test_degree hq)
  conv_rhs => rw [he]
  simp only [Lagrange.interpolate_apply, map_sum, derivative_C_mul, eval_finsetSum, eval_mul,
    eval_C]
  rw [← Finset.add_sum_erase _ _ (by simp : 0 ∈ Finset.range (q+1)), test_left hq,
    zero_mul, zero_add]
  have hs : (Finset.range (q+1)).erase 0 = Finset.Icc 1 q := by ext; simp; omega
  rw [hs]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [test_rest hi]
  rfl

end EndpointWeights

open EndpointWeights

theorem solution (q : ℕ) (hq : 0 < q) (K : ℝ) (hK : 0 < K) :
    chebW q (1 / K) = 1 / (1 / K) * ((4 * (q : ℝ) ^ 2 - 1) / 3) ∧
      chebW q (1 / K) ≤ 4 / 3 * (q : ℝ) ^ 2 * K := by
  have he : chebW q (1/K) = 1 / (1/K) * ((4 * (q:ℝ)^2 - 1) / 3) := by
    unfold chebW
    rw [Finset.sum_congr rfl (fun i hi =>
      abs_weight (Finset.mem_Icc.mp hi).2 (1/K) (by positivity)),
      ← Finset.mul_sum, interpolate_deriv hq]
    ring
  refine ⟨he, ?_⟩
  rw [he, one_div, one_div, inv_inv]
  nlinarith
