-- Prove2me | Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
-- name    : SymBoolFunc_Moments
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:16:15.763243+00:00
-- url     : https://prove2.me/theorems/38e7d110-ee87-558d-9d67-72aa6d40011c
-- title:
--   Alternating binomial moments $m_j(H)$ and the sign data $2F(k)-1$ of a profile
-- statement:
--   - **`moment H j`**: for data $H:\{0,\ldots,n\}\to K$ ($K$ a field of characteristic zero) and $j\ge0$, the alternating binomial moment
--   $$m_j(H)=\sum_{k=0}^n(-1)^k\binom nk\,k^j\,H(k),$$
--   the moments $m_j(G)$ of Lemma 3.1 (Section 3.2) with $N=n$.
--   - **`signProfile F i`** $=2F(i)-1\in\{-1,1\}\subset\mathbb Q$, the sign value of the profile at $i\in\{0,\ldots,n\}$; these are the entries $Z_i$ of the sign word of Section 3.2.
--
--   Lemma 3.1 states that $m_j(G)=0$ for $0\le j<r$ exactly when $\deg q_G<N+1-r$; applied to the profile this turns a large deficit into vanishing moments, the starting point of the whole proof.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.2, Lemma 3.1 (moments $m_j$) and the sign word $Z_k=2F(k)-1$ of eq. (3.2). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Moments.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic

namespace SymBoolFunc

open Polynomial Finset

variable {K : Type*} [Field K] [CharZero K]

/-- The manuscript's `M_j(H)`, with the sign `(-1)^k`. -/
def moment {n : ℕ} (H : Fin (n + 1) → K) (j : ℕ) : K :=
  ∑ k : Fin (n + 1), (-1 : K) ^ k.val * (n.choose k.val : K) *
    (k.val : K) ^ j * H k

/-- Sign data associated with the Boolean profile. -/
def signProfile {n : ℕ} (F : Profile n) (i : Fin (n + 1)) : ℚ :=
  2 * boolValue (F i) - 1

end SymBoolFunc


