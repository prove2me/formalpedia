-- Prove2me | Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
-- name    : SymBoolFunc_Companion
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:26:30.001169+00:00
-- url     : https://prove2.me/theorems/622a4569-eabe-5911-9c6d-451e90dc1179
-- title:
--   The companion matrix of a recurrence with coefficient vector $c$
-- statement:
--   - **`recurrenceCompanion c`**: for $c=(c_0,\ldots,c_d)$, the $(d+1)\times(d+1)$ matrix $\mathsf C$ with ones on the subdiagonal and last column $c$:
--   $$\mathsf C_{i,j}=\mathbf 1_{i=j+1}\ (j<d),\qquad \mathsf C_{i,d}=c_i .$$
--   The `@[simp]` lemmas give these entries.
--
--   If $x_{k+d+1}=\sum_{j=0}^dc_jx_{k+j}$, then right multiplication by $\mathsf C$ carries the Hankel matrix $\mathsf B_h=(x_{h+i+j})$ to $\mathsf B_{h+1}$. This is the companion-matrix step in the proof of Lemma 4.4 (giving $\mathcal H_d(k+1)=(-1)^dp_0\mathcal H_d(k)$) and the relation $\mathsf B_h=\mathsf B_0\mathsf C^h$ in Lemma 5.4.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.5 (proof of Lemma 4.4) and Section 5.3 (proof of Lemma 5.4). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Companion.lean

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence

namespace SymBoolFunc

open Matrix Polynomial

variable {K : Type*} [Zero K] [One K]

/-- The companion matrix for a positive-order recurrence. -/
def recurrenceCompanion {d : ℕ} (c : Fin (d + 1) → K) : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of (fun i j ↦ Fin.lastCases (c i) (fun j : Fin d ↦ if i = j.succ then 1 else 0) j)

@[simp] theorem recurrenceCompanion_castSucc {d : ℕ} (c : Fin (d + 1) → K)
    (i : Fin (d + 1)) (j : Fin d) :
    recurrenceCompanion c i j.castSucc = if i = j.succ then 1 else 0 := by
  simp [recurrenceCompanion]

@[simp] theorem recurrenceCompanion_last {d : ℕ} (c : Fin (d + 1) → K) (i : Fin (d + 1)) :
    recurrenceCompanion c i (Fin.last d) = c i := by simp [recurrenceCompanion]

variable {K : Type*} [Field K]

end SymBoolFunc


