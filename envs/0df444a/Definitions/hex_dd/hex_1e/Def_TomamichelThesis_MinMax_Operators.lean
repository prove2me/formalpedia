-- Prove2me | Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators
-- name    : TomamichelThesis_MinMax_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:55.157181+00:00
-- url     : https://prove2.me/theorems/dd1e0836-64ed-53ed-8ff0-71174213f320
-- title:
--   Sub-normalized states, positive part, trace and operator norms, Kraus CPMs, isometries and the generalized trace distance $D(\rho,\tau)$
-- statement:
--   A finite-dimensional Hilbert space $\mathcal H_A$ is $\mathbb C^a$ for a finite index type $a$, with $d_A=|a|$; a bipartite operator on $\mathcal H_A\otimes\mathcal H_B$ is a matrix indexed by $a\times b$. $X\le Y$ means $Y-X$ is positive semi-definite.
--
--   * **Sub-normalized states** (p. 35): $\mathcal S_\le(\mathcal H)=\{\rho\ge 0:\ 0<\operatorname{tr}\rho\le 1\}$.
--   * For Hermitian $A=\sum_i\lambda_i|v_i\rangle\langle v_i|$ and $f:\mathbb R\to\mathbb R$, $f(A)=\sum_i f(\lambda_i)|v_i\rangle\langle v_i|$. The **positive part** is $\{K\}_+=\sum_{\lambda_i>0}\lambda_i|v_i\rangle\langle v_i|$, the **square root** of $A\ge0$ is $\sqrt A$.
--   * **Trace norm** $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$ (sum of singular values); **operator norm** $\|X\|_\infty$ (largest singular value).
--   * **Generalized trace distance** (Definition 3.1): $D(\rho,\tau)=\max\{\operatorname{tr}\{\rho-\tau\}_+,\operatorname{tr}\{\tau-\rho\}_+\}$.
--   * A **completely positive map** from $\mathcal H$ to $\mathcal H'$ is given by finitely many Kraus operators $E_k:\mathcal H\to\mathcal H'$, $\mathcal E[X]=\sum_kE_kXE_k^\dagger$, with adjoint $\mathcal E^\dagger[Y]=\sum_kE_k^\dagger YE_k$. It is **trace non-increasing** if $\operatorname{tr}\mathcal E[M]\le\operatorname{tr}M$ for all $M\ge0$ (p. 32) and **sub-unital** if $\mathcal F[1]\le 1$ (Table 4.1 vi). $\mathcal E$ acts on the second factor of a bipartite space through the Kraus operators $1\otimes E_k$, and on the first through $F_k\otimes 1$.
--   * $V:\mathcal H\to\mathcal H'$ is an **isometry** if $V^\dagger V=1$.
--   * For $L$ on $\mathcal H_{A_1}\otimes\mathcal H_{B_1}$ and $K$ on $\mathcal H_{A_2}\otimes\mathcal H_{B_2}$, $L\otimes K$ is regarded as an operator on $\mathcal H_{A_1A_2}\otimes\mathcal H_{B_1B_2}$.
--
--   **Formalization Note** The partial traces are the published `WildeQIT.partialTraceRight` ($\operatorname{tr}_B$) and `partialTraceLeft` ($\operatorname{tr}_A$). Functions of a Hermitian matrix use Mathlib's `Matrix.IsHermitian.cfc`; `hermFun` returns $0$ on a non-Hermitian matrix, a branch no statement uses. The trace norm is the sum of square roots of the eigenvalues of $X^\dagger X$; the operator norm is Mathlib's $\ell^2$ operator norm. A CPM is encoded by its Kraus family (Lemma 2.3, p. 33: complete positivity is equivalent to a finite Kraus representation). `tensorAB L K` reorders the index of $L\otimes K$ from $(a_1\times b_1)\times(a_2\times b_2)$ to $(a_1\times a_2)\times(b_1\times b_2)$.
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Section 2.1 (pp. 31–33), Section 2.2.1 (p. 35), Definition 3.1 (p. 47), Table 4.1 (p. 66)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.MinMax

/-!
# Operators, states, completely positive maps and the generalized trace distance

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Section 2.1 (pp. 31–33), Section 2.2.1 (p. 35), Definition 3.1 (p. 47).

* A finite-dimensional Hilbert space `H_A` is `ℂ^a` for a finite type `a`; operators on it are
  `Matrix a a ℂ`; `d_A = Fintype.card a`. A bipartite operator on `H_A ⊗ H_B` is indexed by `a × b`
  (Mathlib's Kronecker convention `⊗ₖ`). The partial traces are the published
  `WildeQIT.partialTraceRight` (`tr_B`) and `WildeQIT.partialTraceLeft` (`tr_A`).
* The operator inequality `X ≤ Y` is `(Y - X).PosSemidef`.
* A completely positive map (CPM, Definition 2.2) from `H` to `H'` is given by a finite family of
  Kraus operators `E : κ → Matrix n' n ℂ`, `E[X] = ∑ₖ Eₖ X Eₖ†` (Lemma 2.3: every CPM has such a
  representation and every such map is a CPM). Its adjoint is `E†[Y] = ∑ₖ Eₖ† Y Eₖ`.
-/

/-- The sub-normalized states `S≤(H) = {ρ ∈ P(H) : 0 < tr ρ ≤ 1}` (p. 35). -/
def IsSubnormalized {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ 0 < ρ.trace.re ∧ ρ.trace.re ≤ 1

/-- A real function applied to a Hermitian matrix through its spectral decomposition
(`0` on a non-Hermitian matrix; every use is on a Hermitian one). -/
noncomputable def hermFun {n : Type} [Fintype n] [DecidableEq n] (f : ℝ → ℝ)
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  if h : A.IsHermitian then h.cfc f else 0

/-- The positive part `{K}₊` of a Hermitian operator: the sum of its positive spectral terms. -/
noncomputable def posPart {n : Type} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) :
    Matrix n n ℂ :=
  hermFun (fun x => max x 0) K

/-- The square root `√A` of a positive semi-definite operator. -/
noncomputable def msqrt {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  hermFun Real.sqrt A

/-- The Schatten 1-norm (trace norm) `‖X‖₁ = tr √(X† X)`. -/
noncomputable def traceNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

section
open scoped Matrix.Norms.L2Operator

/-- The operator norm `‖X‖∞` (largest singular value). -/
noncomputable def opNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) : ℝ :=
  ‖X‖

end

/-- Definition 3.1: the generalized trace distance
`D(ρ, τ) = max {tr{ρ − τ}₊, tr{τ − ρ}₊}`. -/
noncomputable def genTraceDist {n : Type} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ) : ℝ :=
  max (posPart (ρ - τ)).trace.re (posPart (τ - ρ)).trace.re

/-- The CPM with Kraus operators `E`: `E[X] = ∑ₖ Eₖ X Eₖ†`. -/
def krausMap {n n' κ : Type} [Fintype n] [Fintype κ] (E : κ → Matrix n' n ℂ)
    (X : Matrix n n ℂ) : Matrix n' n' ℂ :=
  ∑ k, E k * X * (E k)ᴴ

/-- The adjoint map `E†[Y] = ∑ₖ Eₖ† Y Eₖ` (so `E†[1] = ∑ₖ Eₖ† Eₖ`). -/
def krausAdj {n n' κ : Type} [Fintype n'] [Fintype κ] (E : κ → Matrix n' n ℂ)
    (Y : Matrix n' n' ℂ) : Matrix n n ℂ :=
  ∑ k, (E k)ᴴ * Y * E k

/-- Trace non-increasing (p. 32): `tr E[M] ≤ tr M` for all `M ∈ P(H)`. -/
def IsTraceNonIncreasing {n n' κ : Type} [Fintype n] [Fintype n'] [Fintype κ]
    (E : κ → Matrix n' n ℂ) : Prop :=
  ∀ M : Matrix n n ℂ, M.PosSemidef → (krausMap E M).trace.re ≤ M.trace.re

/-- Sub-unital (Table 4.1 vi): `F[1] ≤ 1`. -/
def IsSubUnital {n n' κ : Type} [Fintype n] [DecidableEq n] [DecidableEq n'] [Fintype κ]
    (F : κ → Matrix n' n ℂ) : Prop :=
  (1 - krausMap F (1 : Matrix n n ℂ)).PosSemidef

/-- `id_A ⊗ E`: the CPM `E` acting on the second tensor factor. -/
def onRight {m n n' κ : Type} [DecidableEq m] (E : κ → Matrix n' n ℂ) :
    κ → Matrix (m × n') (m × n) ℂ :=
  fun k => (1 : Matrix m m ℂ) ⊗ₖ E k

/-- `F ⊗ id_B`: the CPM `F` acting on the first tensor factor. -/
def onLeft {n n' m κ : Type} [DecidableEq m] (F : κ → Matrix n' n ℂ) :
    κ → Matrix (n' × m) (n × m) ℂ :=
  fun k => F k ⊗ₖ (1 : Matrix m m ℂ)

/-- `V` is an isometry: `V† V = 1`. -/
def IsIsometry {n n' : Type} [Fintype n'] [DecidableEq n] (V : Matrix n' n ℂ) : Prop :=
  Vᴴ * V = 1

/-- The tensor product `L_{A₁B₁} ⊗ K_{A₂B₂}` as an operator on `H_{A₁A₂} ⊗ H_{B₁B₂}`
(index `(a₁ × a₂) × (b₁ × b₂)`). -/
def tensorAB {a₁ b₁ a₂ b₂ : Type} (L : Matrix (a₁ × b₁) (a₁ × b₁) ℂ)
    (K : Matrix (a₂ × b₂) (a₂ × b₂) ℂ) :
    Matrix ((a₁ × a₂) × (b₁ × b₂)) ((a₁ × a₂) × (b₁ × b₂)) ℂ :=
  Matrix.of fun i j => L (i.1.1, i.2.1) (j.1.1, j.2.1) * K (i.1.2, i.2.2) (j.1.2, j.2.2)

end TomamichelThesis.MinMax


