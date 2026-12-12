-- Prove2me | Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
-- name    : SymBoolFunc_TwoSidedRecurrence
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:21:26.849271+00:00
-- url     : https://prove2.me/theorems/cf7a3f35-8c6f-5512-b010-71a86d1ea588
-- title:
--   State-shift bijection of a recurrence, two-sided state vectors, and $P(\mathsf S)y=0$ on $\mathbb Z$
-- statement:
--   Let $R$ be a commutative ring and $c=(c_0,\ldots,c_d)\in R^{d+1}$ with $c_0$ a unit.
--
--   - **`recurrenceTupleEquiv c h0`**: the shift on states of $d+1$ consecutive values,
--   $$(v_0,\ldots,v_d)\longmapsto\Bigl(v_1,\ldots,v_d,\ \sum_{j=0}^d c_jv_j\Bigr),$$
--   as a permutation of $R^{d+1}$. Its explicit inverse is $(v_0,\ldots,v_d)\mapsto\bigl((v_d-\sum_{j<d}c_{j+1}v_j)c_0^{-1},v_0,\ldots,v_{d-1}\bigr)$. The `@[simp]` lemmas give its coordinates.
--   - **`recurrenceState c h0 v k`**: the state at an integer position $k\in\mathbb Z$, i.e. the $k$-th power (possibly negative) of this permutation applied to the initial state $v$; at $k=0$ it is $v$.
--   - **`TwoSidedPolynomialRecurrence y P`**: a two-sided sequence $y:\mathbb Z\to R$ *satisfies* $P(z)=\sum_jp_jz^j$, i.e.
--   $$(P(\mathsf S)y)_k=\sum_j p_j\,y_{k+j}=0\qquad\text{for every }k\in\mathbb Z .$$
--
--   Section 3.3 notes that, when $P$ is monic with $P(0)\neq0$, any $\deg P$ consecutive values determine a unique two-sided solution. Invertibility of the state shift gives exactly this. The relation "$y$ satisfies $P$" underlies minimal polynomials, components, and the central recurrence of Theorem 4.1.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.3 (Recurrences: two-sided solutions of a regular recurrence). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/TwoSidedRecurrence.lean

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence

namespace SymBoolFunc

open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- The shift on a state of consecutive values, with its explicit inverse. -/
noncomputable def recurrenceTupleEquiv {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) : Equiv.Perm (Fin (d + 1) → R) where
  toFun v := Fin.snoc (fun j : Fin d ↦ v j.succ) (∑ j, v j * c j)
  invFun v := Fin.cons
    ((v (Fin.last d) - ∑ j : Fin d, v j.castSucc * c j.succ) * (↑h0.unit⁻¹ : R))
    (fun j : Fin d ↦ v j.castSucc)
  left_inv v := by
    have hi : c 0 * (↑h0.unit⁻¹ : R) = 1 := h0.mul_val_inv
    ext i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.snoc_last, Fin.snoc_castSucc, Fin.sum_univ_succ,
        add_sub_cancel_right]
      rw [mul_assoc, hi, mul_one]
    | succ i => simp
  right_inv v := by
    have hi : (↑h0.unit⁻¹ : R) * c 0 = 1 := h0.val_inv_mul
    ext i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [mul_assoc, hi, mul_one]
      exact sub_add_cancel _ _
    | cast i => simp

@[simp] theorem recurrenceTupleEquiv_castSucc {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (j : Fin d) :
    recurrenceTupleEquiv c h0 v j.castSucc = v j.succ := by
  simp [recurrenceTupleEquiv]

@[simp] theorem recurrenceTupleEquiv_last {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) :
    recurrenceTupleEquiv c h0 v (Fin.last d) = ∑ j, v j * c j := by
  simp [recurrenceTupleEquiv]

/-- The state vector at any integer position. -/
noncomputable def recurrenceState {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) : Fin (d + 1) → R :=
  (recurrenceTupleEquiv c h0 ^ k) v

@[simp] theorem recurrenceState_zero {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) : recurrenceState c h0 v 0 = v := by
  simp [recurrenceState]

/-- Applying the actual characteristic polynomial at every integer shift. -/
def TwoSidedPolynomialRecurrence (y : ℤ → R) (P : R[X]) : Prop :=
  ∀ k : ℤ, P.sum (fun j a ↦ y (k + j) * a) = 0

end SymBoolFunc


