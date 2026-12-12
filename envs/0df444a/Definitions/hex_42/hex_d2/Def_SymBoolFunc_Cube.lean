-- Prove2me | Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
-- name    : SymBoolFunc_Cube
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:16:38.360252+00:00
-- url     : https://prove2.me/theorems/42d2548d-022c-5cfa-a136-20557b23c377
-- title:
--   The Boolean cube $\{0,1\}^n$ as subsets of $[n]$, and squarefree coefficient arrays
-- statement:
--   - **`Cube n`**: the vertices of the Boolean cube $\{0,1\}^n$, encoded as finite subsets $X\subseteq\{1,\ldots,n\}$ (the set of coordinates equal to one); the Hamming weight is $|x|=|X|$.
--   - **`CubeCoefficients n K`**: arrays $a=(a_S)_{S\subseteq[n]}$ of coefficients in $K$ indexed by subsets, i.e. the coefficients of the squarefree monomials $x^S=\prod_{i\in S}x_i$.
--
--   These encode functions on $\{0,1\}^n$ and their multilinear representations (Section 1), used for the exact real degree $\deg_{\mathbb R}$ in Lemma 3.1 and for the Fourier and resiliency statements of Corollaries 1.3 and 1.4.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 1 (Introduction), multilinear representation; used in Lemma 3.1 and Corollaries 1.3–1.4. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Cube.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments

namespace SymBoolFunc

open Finset Polynomial

/-- Boolean cube vertices as sets of coordinates equal to one. -/
abbrev Cube (n : ℕ) := Finset (Fin n)

/-- Coefficients of squarefree monomials. -/
abbrev CubeCoefficients (n : ℕ) (K : Type*) := Cube n → K

end SymBoolFunc


