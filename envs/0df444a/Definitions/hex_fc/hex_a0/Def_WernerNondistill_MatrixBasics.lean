-- Prove2me | Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
-- name    : WernerNondistill_MatrixBasics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:12.757034+00:00
-- url     : https://prove2.me/theorems/fca000b8-8be0-5c2e-9247-3e7fc4bffdb5
-- title:
--   Hilbert–Schmidt norm, traceless parts $\Pi^0$, $s_1^2+s_2^2$, Kronecker sum and $\kappa_{m,n}$
-- statement:
--   All spaces are finite-dimensional and complex with fixed orthonormal bases; operators are matrices over finite index types, and $L(U\otimes V)$ is indexed by $U\times V$.
--
--   - $\|X\|_2^2=\mathrm{Tr}(X^*X)=\sum_{a,b}|X_{ab}|^2$ (`frobSq`), $\|v\|^2=\sum_a|v_a|^2$ (`vecNormSq`), $\langle Z,X\rangle_{HS}=\mathrm{Tr}(Z^*X)$ (`hsInner`).
--   - $\Pi^0(X)=X-\frac{\mathrm{Tr}X}{\dim}I$ (`tracelessPart`), so $\Pi^0_U$, $\Pi^0_V$ use $m=\dim U$, $n=\dim V$ (Sec. 6).
--   - $s_1(X)^2+s_2(X)^2$ (`kyFan2Sq`) is the sum of the two largest eigenvalues of $X^*X$, the eigenvalues sorted nonincreasingly (0 if the dimension is below two), and $\|X\|_{(2),2}=\sqrt{s_1(X)^2+s_2(X)^2}$ (`kyFan2`).
--   - The Kronecker sum $M=A\otimes I_V+I_U\otimes B$ (Eq. (95)) and $\kappa_{m,n}=2$ if $\frac1m+\frac1n\ge\frac12$, $3-\frac2m-\frac2n$ otherwise (Eq. (98)), computed in $\mathbb R$.
--
--   **Formalization Note.** The bipartite partial traces $\mathrm{Tr}_UC\in L(V)$, $(\mathrm{Tr}_UC)_{jj'}=\sum_iC_{(i,j),(i,j')}$, and $\mathrm{Tr}_VC\in L(U)$ are the published `WernerTwoCopy.tr1`, `WernerTwoCopy.tr2`. The singular values enter only through the sorted eigenvalues (`eigenvalues₀`, antitone) of the Hermitian matrix $X^*X$, never through an unsorted list or a supremum over orthonormal pairs.
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Sec. 2, pp. 3–4; Sec. 6, p. 12; Sec. 10, p. 19

import Mathlib

/-!
# Hilbert–Schmidt norm, traceless parts, Ky Fan two-norm, Kronecker sum, `κ_{m,n}`

Bharti, Gajjala, Haug, *Two-copy nondistillability of Werner states: sharp partial-trace
inequalities and finite-copy extensions*, arXiv:2607.24479v1, Sec. 2, pp. 3–4; Sec. 6, p. 12:

* "All Hilbert spaces are finite-dimensional and complex. Orthonormal bases are fixed whenever
  transpose or entrywise conjugation is used. The Hilbert–Schmidt inner product is
  `⟨X, Y⟩_HS := Tr(X*Y)`, `‖X‖₂² = Tr(X*X)`. The vector inner product is conjugate-linear in the
  first variable."
* "`s1(X) ≥ s2(X) ≥ ⋯` are the singular values of `X`." "We also use the Euclidean Ky Fan two-norm
  `‖X‖_(2),2 := √(s1(X)² + s2(X)²)`."
* "Let `m = dim U` and `n = dim V`, and define `Π⁰_U(X) = X − (Tr X/m) I_U`,
  `Π⁰_V(Y) = Y − (Tr Y/n) I_V`."

Operators on finite-dimensional spaces are matrices over finite index types in the fixed bases;
`L(U ⊗ V)` is `Matrix (U × V) (U × V) ℂ`. The bipartite partial traces `Tr_U C ∈ L(V)` and
`Tr_V C ∈ L(U)` are the published `WernerTwoCopy.tr1` and `WernerTwoCopy.tr2`.
-/

open Matrix

namespace WernerNondistill

/-- The squared Hilbert–Schmidt norm `‖X‖₂² = Tr(X*X) = ∑_{a,b} |X_{ab}|²`. -/
noncomputable def frobSq {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : ℝ :=
  ∑ a, ∑ b, ‖X a b‖ ^ 2

/-- The squared Euclidean norm `‖v‖² = ∑_a |v_a|²` of a vector. -/
noncomputable def vecNormSq {m : Type*} [Fintype m] (v : m → ℂ) : ℝ :=
  ∑ a, ‖v a‖ ^ 2

/-- The Hilbert–Schmidt inner product `⟨Z, X⟩_HS = Tr(Z* X)` (conjugate-linear in `Z`). -/
def hsInner {m : Type*} [Fintype m] (Z X : Matrix m m ℂ) : ℂ :=
  (Zᴴ * X).trace

/-- The traceless part `Π⁰(X) = X − (Tr X / dim) I` (Sec. 6, p. 12), `dim` the cardinality of the
index type. (At dimension `0` the matrix is empty and the division is never seen.) -/
noncomputable def tracelessPart {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    Matrix m m ℂ :=
  X - (X.trace / (Fintype.card m : ℂ)) • (1 : Matrix m m ℂ)

/-- `s1(X)² + s2(X)²`: the sum of the two largest eigenvalues of the positive semidefinite matrix
`X* X` (the squares of the two largest singular values), with the eigenvalues sorted
nonincreasingly (`eigenvalues₀` is antitone); `0`-padded when the dimension is below two. -/
noncomputable def kyFan2Sq {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) : ℝ :=
  ∑ i : Fin (Fintype.card m),
    if (i : ℕ) < 2 then (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀ i else 0

/-- The Euclidean Ky Fan two-norm `‖X‖_(2),2 = √(s1(X)² + s2(X)²)` (Sec. 2.1, p. 4). -/
noncomputable def kyFan2 {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) : ℝ :=
  Real.sqrt (kyFan2Sq X)

/-- The Kronecker sum `M = A ⊗ I_V + I_U ⊗ B` (Eq. (95), p. 19). -/
def kronSum {U V : Type*} [DecidableEq U] [DecidableEq V] (A : Matrix U U ℂ)
    (B : Matrix V V ℂ) : Matrix (U × V) (U × V) ℂ :=
  Matrix.kroneckerMap (· * ·) A (1 : Matrix V V ℂ) +
    Matrix.kroneckerMap (· * ·) (1 : Matrix U U ℂ) B

/-- The constant `κ_{m,n}` of Eq. (98), p. 19: `2` if `1/m + 1/n ≥ 1/2`, and `3 − 2/m − 2/n` if
`1/m + 1/n < 1/2` (computed in `ℝ`). -/
noncomputable def kappa (m n : ℕ) : ℝ :=
  if (1 : ℝ) / 2 ≤ 1 / (m : ℝ) + 1 / (n : ℝ) then 2 else 3 - 2 / (m : ℝ) - 2 / (n : ℝ)

end WernerNondistill


