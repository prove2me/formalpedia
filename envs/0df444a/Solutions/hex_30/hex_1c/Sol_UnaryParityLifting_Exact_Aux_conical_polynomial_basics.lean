-- Prove2me | solution 1 for UnaryParityLifting.Exact.Aux.conical_polynomial_basics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:44.003649+00:00
-- url     : https://prove2.me/submissions/3e4a615c-3615-4247-b53e-37a7b8dc3e8c

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

open UnaryParityLifting.Exact

namespace BASCon

noncomputable def fac {V : Type*} (o : Option Bool) (v : V) : MvPolynomial V ℝ :=
  match o with
  | none => 1
  | some true => MvPolynomial.X v
  | some false => 1 - MvPolynomial.X v

lemma termPolynomial_eq {V : Type*} [Fintype V] [DecidableEq V] (t : Term V) :
    termPolynomial t = ∏ v, fac (t v) v := rfl

lemma fac_degreeOf {V : Type*} [DecidableEq V] (o : Option Bool) (v w : V) :
    MvPolynomial.degreeOf w (fac o v) ≤ if v = w then 1 else 0 := by
  rcases o with _ | _ | _
  · simp [fac]
  · refine (MvPolynomial.degreeOf_sub_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X]
    by_cases h : v = w <;> simp [h, eq_comm]
  · simp only [fac]
    rw [MvPolynomial.degreeOf_X]
    by_cases h : v = w <;> simp [h, eq_comm]

lemma fac_totalDegree {V : Type*} (o : Option Bool) (v : V) :
    (fac o v).totalDegree ≤ if o.isSome then 1 else 0 := by
  rcases o with _ | _ | _
  · simp [fac]
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  · simp [fac, MvPolynomial.totalDegree_X]

lemma fac_eval {V : Type*} (o : Option Bool) (v : V) (x : V → Bool) :
    MvPolynomial.eval (fun v => realBit (x v)) (fac o v) =
      if (∀ b, o = some b → x v = b) then 1 else 0 := by
  rcases o with _ | _ | _
  · simp [fac]
  · cases h : x v <;> simp [fac, realBit, h]
  · cases h : x v <;> simp [fac, realBit, h]

theorem term_basics {V : Type*} [Fintype V] [DecidableEq V] (t : Term V) :
    Multilinear (termPolynomial t) ∧ (termPolynomial t).totalDegree ≤ termDegree t ∧
    ∀ x : V → Bool, termValue t x = if (∀ v b, t v = some b → x v = b) then 1 else 0 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro d hd w
    refine (MvPolynomial.le_degreeOf_of_mem_support w hd).trans ?_
    rw [termPolynomial_eq]
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun v _ => fac_degreeOf (t v) v w).trans ?_
    simp
  · rw [termPolynomial_eq]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun v _ => fac_totalDegree (t v) v).trans ?_
    unfold termDegree
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  · intro x
    unfold termValue
    rw [termPolynomial_eq, map_prod]
    simp_rw [fac_eval]
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, Finset.mem_univ, true_implies]

end BASCon

open BASCon in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (J : ConicalRepresentation V) :
    Multilinear J.polynomial ∧ (∀ R, J.DegreeLE R → J.polynomial.totalDegree ≤ R) ∧
    ∀ x : V → Bool, MvPolynomial.eval (fun v => realBit (x v)) J.polynomial = J.value x ∧
      0 ≤ J.value x ∧ J.value x ≤ J.mass := by
  classical
  have hv : ∀ (t : Term V) (x : V → Bool), termValue t x = 0 ∨ termValue t x = 1 := by
    intro t x
    rw [(term_basics t).2.2 x]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro d hd w
    refine (MvPolynomial.le_degreeOf_of_mem_support w hd).trans ?_
    unfold ConicalRepresentation.polynomial
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
    refine Finset.sup_le fun t _ => ?_
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_le_iff]
    exact fun m hm => (term_basics t).1 m hm w
  · intro R hR
    unfold ConicalRepresentation.polynomial
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun t _ => ?_
    by_cases ht : J.coefficient t = 0
    · simp [ht]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (term_basics t).2.1.trans (hR t ht)
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · simp [ConicalRepresentation.polynomial, ConicalRepresentation.value, termValue]
    · unfold ConicalRepresentation.value
      refine Finset.sum_nonneg fun t _ => mul_nonneg (J.coefficient t).2 ?_
      rcases hv t x with h | h <;> rw [h] <;> norm_num
    · unfold ConicalRepresentation.value ConicalRepresentation.mass
      refine Finset.sum_le_sum fun t _ => ?_
      have := (J.coefficient t).2
      rcases hv t x with h | h <;> rw [h] <;> simp
