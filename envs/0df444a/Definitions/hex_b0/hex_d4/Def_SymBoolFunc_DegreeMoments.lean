-- Prove2me | Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
-- name    : SymBoolFunc_DegreeMoments
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:18:36.016835+00:00
-- url     : https://prove2.me/theorems/b0d42ca4-5239-59ee-8f4f-da94d9e0c999
-- title:
--   The integer sign word $Z_k=2F(k)-1$, extended by zero outside $0,\ldots,n$
-- statement:
--   - **`signWord F k`**: for a profile $F$ on $\{0,\ldots,n\}$ and $k\in\mathbb Z$, the integer
--   $$Z_k=\begin{cases}2F(k)-1\in\{-1,1\},&0\le k\le n,\\ 0,&\text{otherwise.}\end{cases}$$
--
--   This is the *sign word* of Section 3.2. By Lemma 3.1, a deficit at least $r$ gives the vanishing pairings (3.2), $\langle f,Z\rangle=0$ for every test with $\deg f<r$. The sign word is the sequence that the central recurrence (Theorem 4.1) and all later estimates describe.
--
--   **Formalization Note.** Extending by zero lets the word be paired with, and shifted like, two-sided sequences; for example the filtered word $X_k$ of Definition 6.2 is a sum over $Z_{k+j}$ with $Z=0$ beyond $n$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.2, sign word $Z_k=2F(k)-1$ before eq. (3.2). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/DegreeMoments.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform

namespace SymBoolFunc

open Polynomial

/-- The sign word `Z_k = 2F(k) - 1` of a profile, extended by zero outside `0..n`. -/
noncomputable def signWord {n : ℕ} (F : Profile n) (k : ℤ) : ℤ :=
  if h : 0 ≤ k ∧ k.toNat ≤ n then 2 * (boolValue (F ⟨k.toNat, by omega⟩) : ℤ) - 1 else 0

end SymBoolFunc


