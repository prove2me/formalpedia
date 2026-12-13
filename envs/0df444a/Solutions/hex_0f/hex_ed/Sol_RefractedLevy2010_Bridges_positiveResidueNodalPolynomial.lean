-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveResidueNodalPolynomial
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:42:09.087275+00:00
-- url     : https://prove2.me/submissions/994932aa-d99d-4a05-b29b-6f5fe61af75c

import Mathlib
open Polynomial Finset Set
open scoped BigOperators Polynomial
noncomputable section

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (c : ℝ) (hc : c ≠ 0) :
    let s : Finset ι := Finset.univ
    let N := Lagrange.nodal s a
    let Q := C c*N-∑ i ∈ s,C (b i)*Lagrange.nodal (s.erase i) a
    Q.degree = #s ∧ Q.leadingCoeff = c ∧
    ∀ t : ℝ, (∀ i,t ≠ a i) →
      Q.eval t = N.eval t*(c-∑ i,b i/(t-a i)) := by
  intro s N Q
  let R := ∑ i ∈ s,C (b i)*Lagrange.nodal (s.erase i) a
  have hNd : (C c*N).degree = #s := by
    rw [degree_C_mul hc,Lagrange.degree_nodal]
  have hRd : R.degree < (C c*N).degree := by
    rw [hNd]
    have H (i : ι) (hi : i∈s) : (C (b i)*Lagrange.nodal (s.erase i) a).degree < #s := by
      by_cases h : b i = 0
      · rw [h,map_zero,zero_mul,degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_C_mul h,Lagrange.degree_nodal]
        exact WithBot.coe_lt_coe.mpr (Finset.card_erase_lt_of_mem hi)
    dsimp only [R]
    exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 H)
  refine ⟨(degree_sub_eq_left_of_degree_lt hRd).trans hNd,
    (leadingCoeff_sub_of_degree_lt hRd).trans ((Lagrange.nodal_monic (s := s) (v := a)).leadingCoeff_C_mul c),?_⟩
  intro t ht
  have hEval (i : ι) (hi : i∈s) : (Lagrange.nodal (s.erase i) a).eval t =
      N.eval t/(t-a i) := by
    have H := congrArg (Polynomial.eval t) (Lagrange.nodal_eq_mul_nodal_erase (v := a) hi)
    simp only [eval_mul,eval_sub,eval_X,eval_C] at H
    change N.eval t=(t-a i)*(Lagrange.nodal (s.erase i) a).eval t at H
    rw [H,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ht i))]
  dsimp only [Q]
  rw [eval_sub,eval_mul,eval_C,eval_finsetSum,mul_sub,mul_sum,mul_comm c]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_mul,eval_C,hEval i hi]
  ring
