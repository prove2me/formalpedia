-- Prove2me | Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
-- name    : SymBoolFunc_HankelRank
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:20:40.085655+00:00
-- url     : https://prove2.me/theorems/3f7c17a5-2772-57f3-ba98-d6fd91c203b8
-- title:
--   Consecutive Hankel matrices $(x_{k+i+j})_{0\le i,j<d}$ and their determinants
-- statement:
--   - **`hankel x k d`**: for a sequence $x:\mathbb N\to K$, the $d\times d$ Hankel matrix $(x_{k+i+j})_{0\le i,j<d}$ (it uses the entries $x_k,\ldots,x_{k+2d-2}$).
--   - **`hankelDet x k d`** $=\mathcal H_d(k)=\det(x_{k+i+j})_{0\le i,j<d}$. The `@[simp]` lemmas record $\mathcal H_0(k)=1$ and $\mathcal H_1(k)=x_k$.
--
--   Hankel determinants are the main algebraic tool of Section 4. By Lemma 4.3 the integer Hankel determinants of the sign word on the central block vanish. Lemma 4.4 (symmetric trimming, with the condensation identity (4.12)) then extracts a regular minimal recurrence from these vanishing determinants. Nonsingular Hankel matrices (Lemma 3.2) recur in Corollary 5.3 and Lemma 5.4.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.3 (Lemma 3.2) and Section 4.5 (notation $\mathcal H_d(k)$ in Lemma 4.4). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/HankelRank.lean

import Mathlib

namespace SymBoolFunc

open Matrix

variable {K : Type*} [Field K]

/-- A consecutive Hankel matrix. Only the entries from `k` through `k + 2*d - 2`
are used when `d > 0`; the determinant at order zero is one. -/
def hankel (x : ℕ → K) (k d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of (fun i j ↦ x (k + i.val + j.val))

noncomputable def hankelDet (x : ℕ → K) (k d : ℕ) : K := (hankel x k d).det

@[simp] theorem hankelDet_zero (x : ℕ → K) (k : ℕ) : hankelDet x k 0 = 1 := by
  simp [hankelDet]

@[simp] theorem hankelDet_one (x : ℕ → K) (k : ℕ) : hankelDet x k 1 = x k := by
  simp [hankelDet, hankel, Matrix.det_unique]

end SymBoolFunc


