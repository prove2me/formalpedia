-- Prove2me | Definitions.hex_e4.hex_3c.Def_PairwiseQHT_KWise
-- name    : PairwiseQHT_KWise
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:08.050593+00:00
-- url     : https://prove2.me/theorems/e43cb0b6-7ddc-582b-b238-8b2475ed80cd
-- title:
--   Normalized k-wise PGM error and the best k-wise constant C_{N,k} (Eqs. (D3)-(D5))
-- statement:
--   For $I\subseteq[N]$, $\mathrm{Err}^{\mathrm{pg}}_I=\mathrm{Err}^{\mathrm{pg}}(\{A_i\}_{i\in I})$. For $2\le k\le N$ the **normalized $k$-wise PGM error** is
--   $$\overline{\mathrm{Err}}^{\mathrm{pg}}_{N,k}=\binom{N-2}{k-2}^{-1}\sum_{I\subseteq[N],\,|I|=k}\mathrm{Err}^{\mathrm{pg}}_I\qquad\text{(D3)},$$
--   so $\overline{\mathrm{Err}}^{\mathrm{pg}}_{N,2}=\sum_{i<j}\mathrm{Err}^{\mathrm{pg}}(A_i,A_j)$ (D4). The best constant is
--   $$C_{N,k}=\inf\{C\ge0:\ \mathrm{Err}^{\mathrm{pg}}_N\le C\,\overline{\mathrm{Err}}^{\mathrm{pg}}_{N,k}\ \text{for all positive semidefinite }A_1,\dots,A_N\}\qquad\text{(D5)},$$
--   an element of $[0,\infty]$ ($\inf\emptyset=\infty$).
--
--   **Formalization Note** "Positive semidefinite operators" are read as positive operators on $\mathbb C^d$ for every finite $d$ (`EuclideanSpace ℂ (Fin d)`). `pgmConst N k : ℝ≥0∞` is the infimum over admissible $C\in\mathbb R_{\ge0}$, so an empty admissible set gives $\top$, not Lean's real `sInf ∅ = 0`.
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Eqs. (D3)-(D5), p. 9

import Mathlib
import Definitions.hex_45.hex_c6.Def_PairwiseQHT_Errors

open scoped ComplexOrder ENNReal NNReal

/-!
Lee–Lami, arXiv:2609.28440v1, p. 9, Eqs. (D3)-(D5): the normalized `k`-wise PGM error and the
best constant `C_{N,k}` of the `k`-wise PGM reduction, valued in `[0, ∞]` (an empty set of
admissible constants gives `∞`).
-/

noncomputable section

namespace PairwiseQHT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Eq. (D3): `\overline{Err}^pg_{N,k} = binom(N − 2, k − 2)^{-1} Σ_{I ⊆ [N], |I| = k} Err^pg_I`,
with `Err^pg_I` the PGM error of the subfamily `(A_i)_{i ∈ I}`. Used for `2 ≤ k ≤ N`. -/
def kwiseErr {N : ℕ} (A : Fin N → H →L[ℂ] H) (k : ℕ) : ℝ :=
  ((Nat.choose (N - 2) (k - 2) : ℕ) : ℝ)⁻¹ *
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun I => I.card = k),
      errPGM (fun i : I => A i)

/-- Eq. (D5): `C_{N,k} = inf {C ≥ 0 : Err^pg_N ≤ C · \overline{Err}^pg_{N,k} for all positive
semidefinite A_1, …, A_N}`, the operators ranging over every finite dimension `d`
(`EuclideanSpace ℂ (Fin d) = ℂ^d`), valued in `[0, ∞]`. -/
def pgmConst (N k : ℕ) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0) (_ : ∀ (d : ℕ)
      (A : Fin N → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)),
      (∀ i, 0 ≤ A i) → errPGM A ≤ (C : ℝ) * kwiseErr A k), (C : ℝ≥0∞)

end PairwiseQHT


