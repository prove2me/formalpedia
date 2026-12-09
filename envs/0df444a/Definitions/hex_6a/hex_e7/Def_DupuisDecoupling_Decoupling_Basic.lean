-- Prove2me | Definitions.hex_6a.hex_e7.Def_DupuisDecoupling_Decoupling_Basic
-- name    : DupuisDecoupling_Decoupling_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T12:04:02.33822+00:00
-- url     : https://prove2.me/theorems/6ae734ad-1ca6-5bd7-a13b-71558bf29121
-- title:
--   Superoperators, $T\otimes\mathbb I^R$, $\Phi^{AA'}$, $\omega^{A'E}$, swap, $\pi^A$, norms $\|\cdot\|_2,\|\cdot\|_\infty$, partial isometries, fidelity, and the constant $K$
-- statement:
--   A system $A$ is a finite set; its Hilbert space is $\mathbb C^A$, operators $L(A)$ are $A\times A$ complex matrices, a linear map $M^{A\to B}$ is a $B\times A$ matrix, and an operator on $A\otimes B$ is indexed by $A\times B$ (all spaces complex and finite-dimensional, p. 6).
--
--   - A **superoperator** $\mathcal T^{A\to E}$ (p. 7) is a completely positive linear map $L(A)\to L(E)$, not necessarily trace preserving: $\mathcal T\otimes\mathcal I^{\mathbb C^n}$ maps positive semidefinite operators to positive semidefinite operators for every $n$. On an operator on $A\otimes R$ it acts as $\mathcal T\otimes\mathcal I^R$.
--   - $W\cdot\rho^{AR}=(W\otimes\mathbb I^R)\rho(W\otimes\mathbb I^R)^\dagger$ for $W^{A\to B}$ (p. x); $U^{\otimes2}\cdot M=(U\otimes U)M(U\otimes U)^\dagger$.
--   - $\Phi^{AA'}=|\Phi\rangle\langle\Phi|$ with $|\Phi\rangle=|A|^{-1/2}\sum_i|i\rangle^A|i\rangle^{A'}$, $A'\cong A$ (p. 9), and $\omega^{A'E}=(\mathcal T\otimes\mathcal I^{A'})(\Phi^{AA'})$ (Theorem 3.7), an operator on $A'\otimes E$ (generally not normalized).
--   - $\pi^A=\mathbb I^A/|A|$; $F^A$ is the swap of the two copies of $A$; $\mathrm{Tr}_{A_2}$ traces out the middle factor of $(A_1\otimes A_2)\otimes R$.
--   - $M^t$ for $M\ge0$ by functional calculus (inverse powers $\sigma^{-1/2},\sigma^{-1/4}$ for positive definite $\sigma$); $\psi=|\psi\rangle\langle\psi|$; $\||\psi\rangle\|_2=\sqrt{\langle\psi|\psi\rangle}$.
--   - Norms (p. x): $\|M\|_1=\mathrm{Tr}\sqrt{M^\dagger M}$ (published), $\|M\|_2=\sqrt{\mathrm{Tr}\,M^\dagger M}$, $\|M\|_\infty$ the largest singular value.
--   - A **partial isometry** (p. 7) is an operator whose singular values are all $0$ or $1$, i.e. $V^\dagger V$ is a projector.
--   - **Fidelity** (Def. 2.1) $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$, an abbreviation of the published root fidelity `WildeQIT.rootFidelity`. The **fidelity distance** (Def. 2.2) $d_F(\rho,\sigma)=\sqrt{1-F(\rho,\sigma)^2}$ is not redefined here: it is `DupuisDecoupling.Coding.fidDist`, imported from the shared entropy definitions.
--   - $K=\max\{\|\mathcal T(X)\|_1: X\in\mathrm{Herm}(A),\|X\|_1\le1\}$ (Theorem 3.9).
--
--   **Formalization Note** $\omega^{A'E}$ is formed as $(\mathcal I^{A'}\otimes\mathcal T)(\Phi^{A'A})$ so that the conditioning system $E$ is the second factor; $\Phi$ is symmetric under exchanging its factors, so this is the same operator. $\|\cdot\|_\infty$ is Mathlib's $L^2$ operator norm. $K$ is a real supremum over a nonempty bounded set, hence equal to the printed maximum.
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Notation, pp. ix-xi; Section 2.1-2.2, pp. 6-9; Definitions 2.1-2.2, p. 12; Section 3.2, pp. 35-44

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_e4.hex_96.Def_DupuisDecoupling_Coding_Entropy

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-!
# Operators, superoperators, the maximally entangled state, norms and partial isometries

Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
Notation (pp. ix–xi), §2.1–2.2 (pp. 6–9), Definitions 2.1–2.2 (p. 12), §3.2 (pp. 35–44).

* A system `A` is a finite type; its Hilbert space is `ℂ^A`, operators `L(A)` are
  `Matrix A A ℂ`, a linear map `M^{A→B}` is a `Matrix B A ℂ`, and an operator on `A ⊗ B` is a
  `Matrix (A × B) (A × B) ℂ` (Kronecker convention, `A` first).
* A **superoperator** `T^{A→B}` (p. 7) is a completely positive `ℂ`-linear map
  `L(A) → L(B)`, not necessarily trace preserving. `T` acting on `A` of an operator on `A ⊗ R`
  is `T ⊗ I^R`, written with the published tensor product of maps `QFairEx.kronMap`; partial
  traces are the published `QFairEx.ptraceLeft` (trace out the first factor) and
  `QFairEx.ptraceRight` (trace out the second factor).
* `M · N := M N M†` (conjugation, p. x); `π^A = I^A/|A|` (p. x).
* `Φ^{AA'} = |Φ⟩⟨Φ|` with `|Φ⟩ = |A|^{-1/2} Σ_i |i⟩^A |i⟩^{A'}`, `A' ≅ A` (p. 9).
* Norms (p. x): `‖M‖₁ = Tr √(M†M)` (published `WildeQIT.traceNorm`, no factor `1/2`),
  `‖M‖₂ = √(Tr M†M)`, `‖M‖_∞` = largest singular value (Mathlib's `L²` operator norm).
* Fidelity `F(ρ, σ) = ‖√ρ √σ‖₁` (Definition 2.1). The fidelity distance
  `d_F(ρ, σ) = √(1 − F(ρ, σ)²)` (Definition 2.2) is `DupuisDecoupling.Coding.fidDist`, imported.
* A **partial isometry** is an operator whose singular values are all `0` or `1`, equivalently
  `V†V` is a projector (p. 7).
-/

/-- The operator `T ⊗ I^R` applied to an operator on `A ⊗ R`: the superoperator `T^{A→E}` acts on
the first factor only (p. 7, "implicit identities omitted"). -/
noncomputable def applyFirst {A E R : Type} [Fintype A] [DecidableEq A] [Fintype R]
    [DecidableEq R] (T : Matrix A A ℂ →ₗ[ℂ] Matrix E E ℂ) (X : Matrix (A × R) (A × R) ℂ) :
    Matrix (E × R) (E × R) ℂ :=
  QFairEx.kronMap (⇑T) id X

/-- `I^{A'} ⊗ T` applied to an operator on `A' ⊗ A`: the superoperator acts on the second
factor. -/
noncomputable def applySecond {A' A E : Type} [Fintype A'] [DecidableEq A'] [Fintype A]
    [DecidableEq A] (T : Matrix A A ℂ →ₗ[ℂ] Matrix E E ℂ) (X : Matrix (A' × A) (A' × A) ℂ) :
    Matrix (A' × E) (A' × E) ℂ :=
  QFairEx.kronMap id (⇑T) X

/-- **Superoperator** (p. 7): `T : L(A) → L(E)` is completely positive, i.e. `T ⊗ I^{ℂⁿ}` maps
positive semidefinite operators on `A ⊗ ℂⁿ` to positive semidefinite operators, for every `n`.
No trace condition. -/
def IsCP {A E : Type} [Fintype A] [DecidableEq A] (T : Matrix A A ℂ →ₗ[ℂ] Matrix E E ℂ) : Prop :=
  ∀ (n : ℕ) (X : Matrix (A × Fin n) (A × Fin n) ℂ), X.PosSemidef → (applyFirst T X).PosSemidef

/-- Conjugation of the first factor by a (possibly rectangular) operator `W^{A→B}`:
`W · ρ^{AR} = (W ⊗ I^R) ρ^{AR} (W ⊗ I^R)†` (Notation, p. x). -/
def conjFirst {A B R : Type} [Fintype A] [Fintype R] [DecidableEq R] (W : Matrix B A ℂ)
    (ρ : Matrix (A × R) (A × R) ℂ) : Matrix (B × R) (B × R) ℂ :=
  (W ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (W ⊗ₖ (1 : Matrix R R ℂ))ᴴ

/-- The maximally entangled state `Φ^{AA'} = |Φ⟩⟨Φ|`, `|Φ⟩ = |A|^{-1/2} Σ_i |i⟩^A ⊗ |i⟩^{A'}`
(p. 9), on `A ⊗ A'` with `A' = A`. -/
noncomputable def maxEnt (A : Type) [Fintype A] [DecidableEq A] : Matrix (A × A) (A × A) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card A : ℂ))⁻¹ else 0

/-- `ω^{A'E} = (T ⊗ I^{A'})(Φ^{AA'})` (Theorem 3.7, p. 38), as an operator on `A' ⊗ E`
(conditioning system second). Since `Φ` is symmetric under exchange of its two factors, this is
`(I^{A'} ⊗ T)(Φ^{A'A})`. It is not normalized unless `Tr T(π^A) = 1`. -/
noncomputable def choiOmega {A E : Type} [Fintype A] [DecidableEq A]
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix E E ℂ) : Matrix (A × E) (A × E) ℂ :=
  applySecond T (maxEnt A)

/-- The completely mixed state `π^A = I^A/|A|` (p. x). -/
noncomputable def maxMixed (A : Type) [Fintype A] [DecidableEq A] : Matrix A A ℂ :=
  ((Fintype.card A : ℂ))⁻¹ • (1 : Matrix A A ℂ)

/-- The swap operator `F^A` on `A ⊗ A'` (Lemma 3.3, p. 35): `F(|i⟩ ⊗ |j⟩) = |j⟩ ⊗ |i⟩`. -/
def swapOp (A : Type) [DecidableEq A] : Matrix (A × A) (A × A) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- `U^{⊗2} · M = (U ⊗ U) M (U ⊗ U)†` (Lemma 3.4, p. 36). -/
def conjTwo {A : Type} [Fintype A] [DecidableEq A] (U : Matrix A A ℂ)
    (M : Matrix (A × A) (A × A) ℂ) : Matrix (A × A) (A × A) ℂ :=
  (U ⊗ₖ U) * M * (U ⊗ₖ U)ᴴ

/-- The partial trace `Tr_{A₂}` of an operator on `(A₁ ⊗ A₂) ⊗ R`, giving an operator on
`A₁ ⊗ R` (Corollaries 3.10 and 3.13). -/
def ptraceMid {A₁ A₂ R : Type} [Fintype A₂] (X : Matrix ((A₁ × A₂) × R) ((A₁ × A₂) × R) ℂ) :
    Matrix (A₁ × R) (A₁ × R) ℂ :=
  Matrix.of fun p q => ∑ a, X ((p.1, a), p.2) ((q.1, a), q.2)

/-- The power `M^t` of a positive semidefinite operator by the continuous functional calculus
(`x ↦ x^t`); for a positive definite `σ` and `t < 0` it is the inverse power, used for
`σ^{-1/2}` and `σ^{-1/4}`. -/
noncomputable def rpowM {A : Type} [Fintype A] [DecidableEq A] (M : Matrix A A ℂ) (t : ℝ) :
    Matrix A A ℂ :=
  cfc (fun x : ℝ => x ^ t) M

/-- The rank-one operator `ψ = |ψ⟩⟨ψ|` of a vector `|ψ⟩` (p. 7). -/
def proj {A : Type} (ψ : A → ℂ) : Matrix A A ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- The Euclidean norm `‖|ψ⟩‖₂ = √⟨ψ|ψ⟩` of a vector (Notation, p. x). -/
noncomputable def vecNorm {A : Type} [Fintype A] (ψ : A → ℂ) : ℝ :=
  Real.sqrt (∑ i, Complex.normSq (ψ i))

/-- The Hilbert–Schmidt norm `‖M‖₂ = √(Tr M†M)` (Notation, p. x). -/
noncomputable def hsNorm {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  Real.sqrt ((Mᴴ * M).trace.re)

open scoped Matrix.Norms.L2Operator in
/-- The operator norm `‖M‖_∞`, the largest singular value of `M` (Notation, p. x): Mathlib's
`L²` operator norm of `M` as a map `ℂ^n → ℂ^m`. -/
noncomputable def opNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : ℝ :=
  ‖M‖

/-- **Partial isometry** (p. 7): `V^{A→B}` whose singular values are all `0` or `1`,
equivalently `V†V` is a projector (idempotent; it is automatically Hermitian). -/
def IsPartialIsometry {m n : Type} [Fintype m] [Fintype n] (V : Matrix m n ℂ) : Prop :=
  IsIdempotentElem (Vᴴ * V)

/-- **Fidelity** (Definition 2.1, p. 12): `F(ρ, σ) = ‖√ρ √σ‖₁`, the trace norm without a factor
`1/2`; `√·` is `CFC.sqrt`. This is the published `WildeQIT.rootFidelity` (the same object that
`DupuisDecoupling.Coding.fidDist` is built on), not a new definition. -/
noncomputable abbrev fidelity {A : Type} [Fintype A] [DecidableEq A] (ρ σ : Matrix A A ℂ) : ℝ :=
  WildeQIT.rootFidelity ρ σ

/-- The constant `K = max{‖T(X)‖₁ : X ∈ Herm(A), ‖X‖₁ ⩽ 1}` of Theorem 3.9 (p. 44). The set is
nonempty (`X = 0`) and bounded (`T` is linear on a finite-dimensional space), so the real
supremum is its maximum. -/
noncomputable def herm11Norm {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]
    [DecidableEq E] (T : Matrix A A ℂ →ₗ[ℂ] Matrix E E ℂ) : ℝ :=
  sSup {t : ℝ | ∃ X : Matrix A A ℂ, X.IsHermitian ∧ WildeQIT.traceNorm X ≤ 1 ∧
    t = WildeQIT.traceNorm (T X)}

end DupuisDecoupling.Decoupling


