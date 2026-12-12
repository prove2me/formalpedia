-- Prove2me | Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
-- name    : SymBoolFunc_CoefficientHilbertSpace
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:30:17.498708+00:00
-- url     : https://prove2.me/theorems/2f0a0e3c-e20e-5aaa-bf86-03492e534bb1
-- title:
--   Coefficient vectors in $\mathbb C^L$, the polynomial of a vector, and the subspace of multiples of $\mathcal C$
-- statement:
--   - **`coefficientVector L P`** $=(p_0,\ldots,p_{L-1})\in\mathbb C^L$, the first $L$ coefficients of $P$, as a vector of the Euclidean space $\ell^2(\{0,\ldots,L-1\})$ (with the `@[simp]` evaluation rule).
--   - **`vectorPolynomial L`**: the linear map $\mathbb C^L\to\mathbb C[z]$, $v\mapsto\sum_{i<L}v_iz^i$.
--   - **`polynomialMultipleSpace L C`**: the subspace $\{v\in\mathbb C^L: C\mid\sum_iv_iz^i\}$ of coefficient vectors of multiples of a fixed polynomial $C$. The proof that it is closed under addition and scalars is part of the definition.
--
--   In Lemma 6.5 (*Completion*, Section 6.3) the space $\mathcal P_N$ of polynomials of degree at most $N$ carries the coefficient inner product, and $\mathsf V$ is its subspace of multiples of $\mathcal D_1$ (here $L=N+1$). The polynomial $\Theta$ is built from the orthogonal projection of $1$ onto $\mathsf W=\mathsf V^\perp$. It annihilates the outward modes and is close to $1$, which Proposition 6.6 uses.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.3, proof of Lemma 6.5 (Completion). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CoefficientHilbertSpace.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

noncomputable def coefficientVector (L : ℕ) (P : ℂ[X]) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 (fun i ↦ P.coeff i.val)

@[simp] theorem coefficientVector_apply (L : ℕ) (P : ℂ[X]) (i : Fin L) :
    coefficientVector L P i = P.coeff i.val := rfl

noncomputable def vectorPolynomial (L : ℕ) : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] ℂ[X] :=
  (Polynomial.ofFn L).comp (EuclideanSpace.equiv (Fin L) ℂ).toLinearMap

def polynomialMultipleSpace (L : ℕ) (C : ℂ[X]) : Submodule ℂ (EuclideanSpace ℂ (Fin L)) where
  carrier := {v | C ∣ vectorPolynomial L v}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change C ∣ vectorPolynomial L (x + y)
    rw [map_add]
    exact dvd_add hx hy
  smul_mem' := by
    intro c x hx
    change C ∣ vectorPolynomial L (c • x)
    rw [map_smul, smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hx _

end SymBoolFunc


