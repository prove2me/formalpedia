-- Prove2me | Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum
-- name    : UncloneableBit_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:53:23.314638+00:00
-- url     : https://prove2.me/theorems/bf906d1f-495c-500e-9712-e36966295aec
-- title:
--   POVMs, states, channels, trace/operator/normalized Frobenius norms, $|\phi^+\rangle$, $A_b$ and the representations $U^{\otimes m}\otimes\overline U^{\otimes n}$
-- statement:
--   Registers are finite sets $\iota$ with Hilbert space $\mathbb C^\iota$; operators are complex $\iota\times\iota$ matrices; the register $AB$ is the product $A\times B$ and $\otimes$ of operators is the Kronecker product.
--
--   - A **POVM** with outcomes in a finite set $X$ is a family $\{P_x\}_{x\in X}$ of positive semidefinite operators with $\sum_xP_x=I$; a **state** is a positive semidefinite operator of trace one; a **channel** is a completely positive trace-preserving linear map $B(\mathbb C^A)\to B(\mathbb C^B)$; a **projector** is a Hermitian idempotent; a **unit vector** has $\sum_i|v_i|^2=1$.
--   - Norms: $\|X\|_{\mathrm{Tr}}=\tfrac12\|X\|_1=\tfrac12\operatorname{Tr}\sqrt{X^\dagger X}$; $\|X\|$ is the operator norm on $\mathbb C^\iota$ with its Euclidean norm; $\|X\|_f=(\operatorname{Tr}(X^\dagger X)/d)^{1/2}$ is the normalized ("little") Frobenius norm, $d=|\iota|$.
--   - $|\phi^+\rangle_{AA'}=|A|^{-1/2}\sum_a|a\rangle|a\rangle$; for $d=2k$ and the register $\{0,1\}\times[k]$, $A_b=|b\rangle\langle b|\otimes I$; $\bigotimes_{i=1}^n|\phi^+\rangle_{i,n+\sigma(i)}$ is the vector of $(\mathbb C^A)^{\otimes 2n}$ with components $\prod_i\phi^+(x_i,y_{\sigma(i)})$.
--   - $U^{\otimes m}\otimes\overline U^{\otimes n}$ acts on $(\mathbb C^A)^{\otimes m}\otimes(\mathbb C^A)^{\otimes n}$ (index type $(\mathrm{Fin}\,m\to A)\times(\mathrm{Fin}\,n\to A)$), $\overline U$ the entrywise conjugate in the computational basis.
--   - A **unitary representation** of $U(\mathbb C^A)$ on $\mathbb C^B$ is a continuous map $\pi$ with $\pi(UV)=\pi(U)\pi(V)$ and every $\pi(U)$ unitary.
--
--   **Formalization Note** Channels use the published `MatrixMap`, `MatrixMap.IsCompletelyPositive` and `MatrixMap.IsTracePreserving`. The operator norm is the norm of `Matrix.toEuclideanCLM X`. The paper never defines $\|\cdot\|_f$ in words; its proofs (Lemma 5: $\|A\|_{\mathrm{Tr}}\le\frac d2\|A\|_f$; Lemma 9: $\|H\|_f^2=\frac1d\sum\lambda_i^2$) fix the normalization by $1/d$.
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Section 3.1, p. 22; Section 3.2, p. 23; Definition 1, p. 3; Lemmas 5, 13, 14, pp. 9, 13

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled

set_option autoImplicit false

open Matrix ComplexOrder Kronecker

/-!
Finite-dimensional quantum primitives used throughout Bhattacharyya–Broadbent–Culf,
*The uncloneable bit exists* (arXiv:2603.08916v2), Section 3.1 (p. 22) and Section 3.2 (p. 23).

Registers are finite types `ι` (the Hilbert space `ℂ^ι`), operators are complex matrices
`Matrix ι ι ℂ`, a composite register `AB` is the product type `A × B`, and the tensor product of
operators is the Kronecker product `⊗ₖ`. Linear maps between operator spaces are the published
`MatrixMap A B ℂ` with the published predicates `MatrixMap.IsCompletelyPositive` and
`MatrixMap.IsTracePreserving`. The Haar measure is the published
`QAdvFew.PoQOracle.Supplement.haarU` (normalized Haar measure on `Matrix.unitaryGroup ι ℂ`).
-/

namespace UncloneableBit

/-- A POVM with outcomes in the finite set `X` on the register `ι` (p. 22): a family of positive
semidefinite operators summing to the identity. -/
def IsPOVM {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι] (P : X → Matrix ι ι ℂ) :
    Prop :=
  (∀ x, (P x).PosSemidef) ∧ ∑ x, P x = 1

/-- A density operator (state) on the register `ι`: positive semidefinite with trace one. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A quantum channel (p. 22): a completely positive trace-preserving linear map
`B(H_A) → B(H_B)`. -/
def IsChannel {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : MatrixMap A B ℂ) : Prop :=
  Φ.IsCompletelyPositive ∧ Φ.IsTracePreserving

/-- An orthogonal projector: a Hermitian idempotent operator. -/
def IsProjector {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) : Prop :=
  P * P = P ∧ P.IsHermitian

/-- A unit vector of `ℂ^ι` (a pure state `|ψ⟩`). -/
def IsUnitVec {ι : Type*} [Fintype ι] (v : ι → ℂ) : Prop :=
  ∑ i, ‖v i‖ ^ 2 = 1

/-- The trace norm of the paper, `‖X‖_Tr = ½‖X‖₁ = ½ Tr √(X†X)` (p. 22): half the sum of the
singular values of `X`. -/
noncomputable def traceNormTr {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  (∑ i, Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues i)) / 2

/-- The operator norm `‖X‖` (largest singular value): the norm of `X` acting on the Euclidean
space `ℂ^ι`. -/
noncomputable def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X)‖

/-- The normalized ("little") Frobenius norm `‖X‖_f = (Tr(X†X)/d)^{1/2}` on `M_d`, `d = |ι|`
(used in Lemmas 5, 9-11, pp. 9-11). -/
noncomputable def frobN {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt ((Xᴴ * X).trace.re / (Fintype.card ι : ℝ))

/-- The canonical maximally entangled state `|ϕ⁺⟩_{AA'} = |A|^{-1/2} ∑_a |a⟩ ⊗ |a⟩` (p. 22), as a
vector of `ℂ^{A × A}`. -/
noncomputable def phiPlus (A : Type*) [Fintype A] [DecidableEq A] : A × A → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) else 0

/-- `A_b = |b⟩⟨b| ⊗ I` on `H_A = ℂ² ⊗ ℂ^{d/2}`, the register `A = {0,1} × [d/2]` of Definition 1
(p. 3) with `d = 2k`; used in Lemmas 14 and 15 (pp. 13-14). -/
def Abit (k : ℕ) (b : Fin 2) : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ :=
  fun p q => if p.1 = b ∧ q.1 = b ∧ p.2 = q.2 then 1 else 0

/-- The matrix of `U^{⊗m} ⊗ Ū^{⊗n}` on `(ℂ^A)^{⊗m} ⊗ (ℂ^A)^{⊗n}`, the index type
`(Fin m → A) × (Fin n → A)`; `Ū` is the entrywise complex conjugate in the computational basis
(p. 23). -/
def tensorRepMat {A : Type*} (m n : ℕ) (U : Matrix A A ℂ) :
    Matrix ((Fin m → A) × (Fin n → A)) ((Fin m → A) × (Fin n → A)) ℂ :=
  fun p q => (∏ i, U (p.1 i) (q.1 i)) * ∏ j, star (U (p.2 j) (q.2 j))

/-- The representation `U ↦ U^{⊗m} ⊗ Ū^{⊗n}` of `U(ℂ^A)`. -/
def tensorRep (A : Type) [Fintype A] [DecidableEq A] (m n : ℕ) :
    Matrix.unitaryGroup A ℂ → Matrix ((Fin m → A) × (Fin n → A)) ((Fin m → A) × (Fin n → A)) ℂ :=
  fun U => tensorRepMat m n (U : Matrix A A ℂ)

/-- The vector `⊗_{i=1}^n |ϕ⁺⟩_{i, n+σ(i)}` of `(ℂ^A)^{⊗2n}` (Lemma 13, p. 13): the `i`-th of the
first `n` tensor factors is maximally entangled with the `σ(i)`-th of the last `n`. Its component
at `(x, y)` is `∏_i ϕ⁺(x_i, y_{σ(i)})`. -/
noncomputable def pairedPhiPlus (A : Type*) [Fintype A] [DecidableEq A] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : (Fin n → A) × (Fin n → A) → ℂ :=
  fun p => ∏ i, phiPlus A (p.1 i, p.2 (σ i))

/-- A (continuous, finite-dimensional) unitary representation of `U(ℂ^A)` on `ℂ^B` (p. 23): a
continuous group homomorphism into the unitary operators on `ℂ^B`. -/
def IsUnitaryRep {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) : Prop :=
  Continuous π ∧ (∀ U V, π (U * V) = π U * π V) ∧ ∀ U, π U ∈ Matrix.unitaryGroup B ℂ

end UncloneableBit


