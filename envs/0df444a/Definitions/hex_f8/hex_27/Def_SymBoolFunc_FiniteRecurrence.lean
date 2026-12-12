-- Prove2me | Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
-- name    : SymBoolFunc_FiniteRecurrence
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:21:04.091769+00:00
-- url     : https://prove2.me/theorems/f82702b2-beae-5542-8d91-ea63d2f07d85
-- title:
--   Applying a polynomial to a sequence, and recurrences on a finite window $[s,e)$
-- statement:
--   For a sequence $x:\mathbb N\to K$ and $P(z)=\sum_jp_jz^j\in K[z]$:
--
--   - **`recurrenceValue x P k`** $=(P(\mathsf S)x)_k=\sum_j p_j\,x_{k+j}$.
--   - **`PolynomialRecurrenceOn x P s e`**: the word $x$ satisfies the recurrence with characteristic polynomial $P$ on the window $s,\ldots,e-1$, i.e.
--   $$\sum_j p_j\,x_{k+j}=0\qquad\text{for all }k\text{ with }s\le k\text{ and }k+\deg P<e .$$
--
--   This is the notion of a recurrence on a finite word $x_0,\ldots,x_{N-1}$ from Section 3.3, with the window made explicit. Lemma 4.4 produces such a regular monic minimal recurrence on the trimmed central block, and it is the input to Theorem 4.1 and Lemma 5.4.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.3 (monic recurrences on finite words); used in Lemma 4.4 and Theorem 4.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/FiniteRecurrence.lean

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank

namespace SymBoolFunc

open Polynomial Matrix

variable {K : Type*} [Field K]

/-- The polynomial applied to a sequence at one position. -/
noncomputable def recurrenceValue (x : ℕ → K) (P : K[X]) (k : ℕ) : K :=
  P.sum (fun j a ↦ x (k + j) * a)

/-- A polynomial annihilates every shift whose full degree lies in `[s,e)`. -/
def PolynomialRecurrenceOn (x : ℕ → K) (P : K[X]) (s e : ℕ) : Prop :=
  ∀ k, s ≤ k → k + P.natDegree < e → recurrenceValue x P k = 0

end SymBoolFunc


