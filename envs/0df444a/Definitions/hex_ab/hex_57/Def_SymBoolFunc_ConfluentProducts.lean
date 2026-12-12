-- Prove2me | Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
-- name    : SymBoolFunc_ConfluentProducts
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:27:13.830265+00:00
-- url     : https://prove2.me/theorems/ab575a33-0d8f-5535-a231-a2b429487c4a
-- title:
--   Product identities over pairs: symmetric double products as diagonal times squared lower-triangular product
-- statement:
--   This bundle contains no new definitions, only two combinatorial identities and their additive forms.
--
--   1. **`prod_symmetric_eq_diagonal_mul_lower_sq`**: if $f(i,j)=f(j,i)$ for all $i,j\in\{0,\ldots,n-1\}$, in a commutative monoid,
--   $$\prod_{i,j}f(i,j)=\prod_if(i,i)\cdot\Bigl(\prod_{i<j}f(i,j)\Bigr)^2 .$$
--   The additive version **`sum_symmetric_eq_diagonal_add_twice_lower`** reads $\sum_{i,j}f(i,j)=\sum_if(i,i)+2\sum_{i<j}f(i,j)$.
--   2. **`prod_range_eq_prod_fin_lt`**: for $j<n$, $\prod_{i<j}f(i)$ over $i\in\{0,\ldots,j-1\}$ equals $\prod_{i\in\{0,\ldots,n-1\}}\bigl(f(i)\text{ if }i<j\text{, else }1\bigr)$, with the analogous additive statement.
--
--   These are formalization helpers. They rewrite the squared modulus of a confluent Vandermonde determinant, a product over $i<j$, as a product over all ordered pairs of nodes. That form is used in the Lean proof of the Dobrowolski-type height lower bound (5.4), which Corollary 5.6 needs.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, auxiliary lemmas of the Lean formalization, used for the height bound (5.4) behind Corollary 5.6. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ConfluentProducts.lean

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion

namespace SymBoolFunc

open Finset

@[to_additive sum_symmetric_eq_diagonal_add_twice_lower]
theorem prod_symmetric_eq_diagonal_mul_lower_sq {n : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin n → Fin n → M) (hs : ∀ i j, f i j = f j i) :
    (∏ i, ∏ j, f i j) = (∏ i, f i i) *
      (∏ j, ∏ i, if i < j then f i j else 1) ^ 2 := by
  classical
  have he (i j : Fin n) : f i j =
      (if j = i then f i i else 1) *
        ((if i < j then f i j else 1) * (if j < i then f j i else 1)) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne.symm, not_lt.mpr h.le]
    · simp
    · simp [h, h.ne, not_lt.mpr h.le, hs i j]
  calc
    _ = ∏ i, ∏ j, (if j = i then f i i else 1) *
        ((if i < j then f i j else 1) * (if j < i then f j i else 1)) := by
      apply prod_congr rfl
      intro i _
      exact prod_congr rfl (fun j _ ↦ he i j)
    _ = (∏ i, f i i) * ((∏ i, ∏ j, if i < j then f i j else 1) *
        (∏ i, ∏ j, if j < i then f j i else 1)) := by
      simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
    _ = _ := by
      rw [prod_comm (f := fun i j ↦ if i < j then f i j else 1), pow_two]

@[to_additive]
theorem prod_range_eq_prod_fin_lt {n : ℕ} {M : Type*} [CommMonoid M]
    (f : ℕ → M) (j : Fin n) :
    (∏ i ∈ range j.val, f i) = ∏ i : Fin n, if i < j then f i.val else 1 := by
  classical
  have he : (range n).filter (fun i ↦ i < j.val) = range j.val := by
    ext i
    simp only [mem_filter, mem_range]
    have := j.isLt
    omega
  rw [← he, prod_filter, prod_range]
  rfl

end SymBoolFunc


