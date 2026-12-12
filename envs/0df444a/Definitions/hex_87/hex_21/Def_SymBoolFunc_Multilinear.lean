-- Prove2me | Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
-- name    : SymBoolFunc_Multilinear
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:16:56.321012+00:00
-- url     : https://prove2.me/theorems/8721e893-5af9-5835-aff9-5a16d8189d54
-- title:
--   Squarefree exponent vectors and the multilinear polynomial $\sum_S a_S x^S$ of a coefficient array
-- statement:
--   - **`cubeExponent S`**: the exponent vector $\mathbf 1_S\in\mathbb N^n$ of the squarefree monomial $x^S=\prod_{i\in S}x_i$ (value $1$ on $S$, $0$ elsewhere). The `@[simp]` lemmas state its coordinates, that its support is $S$, that its total degree is $|S|$, and that $S\mapsto \mathbf 1_S$ is injective.
--   - **`cubePolynomial a`**: for a coefficient array $a=(a_S)_{S\subseteq[n]}$ over a field $K$, the multilinear polynomial
--   $$\sum_{S\subseteq[n]}a_S\,x^S\in K[x_1,\ldots,x_n];$$
--   `coeff_cubePolynomial` states that its coefficient at $x^S$ is $a_S$.
--
--   Every $f:\{0,1\}^n\to\mathbb R$ has a unique multilinear representation, whose degree is the exact real degree $\deg_{\mathbb R}(f)$ (Section 1). These objects express that notion in the first part of Lemma 3.1, $\deg_{\mathbb R}(F(|x|))=\deg q_F$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 1 (Introduction) and Section 3.2, Lemma 3.1 (degree identification). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Multilinear.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube

namespace SymBoolFunc

open Finset

variable {n : ℕ}

/-- Exponent vector of a squarefree monomial. -/
noncomputable def cubeExponent (S : Cube n) : Fin n →₀ ℕ :=
  Finsupp.indicator S (fun _ _ => 1)

@[simp] theorem cubeExponent_apply (S : Cube n) (i : Fin n) :
    cubeExponent S i = if i ∈ S then 1 else 0 := by
  simp [cubeExponent]

@[simp] theorem cubeExponent_support (S : Cube n) : (cubeExponent S).support = S := by
  ext i
  simp [Finsupp.mem_support_iff]

theorem cubeExponent_injective : Function.Injective (cubeExponent (n := n)) := by
  intro S T h
  simpa using congrArg Finsupp.support h

@[simp] theorem cubeExponent_sum (S : Cube n) :
    (cubeExponent S).sum (fun _ e => e) = S.card := by
  simp [Finsupp.sum]

section Polynomials

variable {K : Type*} [Field K]

/-- The multivariate polynomial of a squarefree coefficient array. -/
noncomputable def cubePolynomial (a : CubeCoefficients n K) : MvPolynomial (Fin n) K :=
  ∑ S : Cube n, MvPolynomial.monomial (cubeExponent S) (a S)

@[simp] theorem coeff_cubePolynomial (a : CubeCoefficients n K) (S : Cube n) :
    (cubePolynomial a).coeff (cubeExponent S) = a S := by
  classical
  simp [cubePolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    cubeExponent_injective.eq_iff]

end Polynomials

end SymBoolFunc


