-- Prove2me | Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
-- name    : SymBoolFunc_Degree
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:17:29.298757+00:00
-- url     : https://prove2.me/theorems/389054ec-63ec-567d-8be0-f6fd1616dd7f
-- title:
--   A chosen cube vertex of prescribed Hamming weight $k$
-- statement:
--   - **`weightVertex k`**: for $0\le k\le n$, a fixed subset $X_k\subseteq[n]$ with $|X_k|=k$, i.e. a vertex of $\{0,1\}^n$ of Hamming weight $k$, picked by the axiom of choice among all such subsets. The lemma `card_weightVertex` states $|X_k|=k$.
--
--   A symmetric function $f(x)=F(|x|)$ takes the value $F(k)$ at $X_k$. These representative vertices link the cube to the grid $\{0,\ldots,n\}$ in the degree identification $\deg_{\mathbb R}(F(|x|))=\deg q_F$ of Lemma 3.1 (Section 3.2).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.2, auxiliary to Lemma 3.1 (degree identification by symmetrization). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Degree.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear

namespace SymBoolFunc

open Finset

variable {n : ℕ}

/-- A canonical choice of a vertex with a specified weight. -/
noncomputable def weightVertex (k : Fin (n + 1)) : Cube n :=
  Classical.choose (Finset.exists_subset_card_eq (n := k.val)
    (s := (Finset.univ : Finset (Fin n)))
    (by simpa using Nat.le_of_lt_succ k.isLt))

@[simp] theorem card_weightVertex (k : Fin (n + 1)) : (weightVertex k).card = k.val :=
  (Classical.choose_spec (Finset.exists_subset_card_eq (n := k.val)
    (s := (Finset.univ : Finset (Fin n)))
    (by simpa using Nat.le_of_lt_succ k.isLt))).2

end SymBoolFunc


