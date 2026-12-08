-- Prove2me | Definitions.hex_0d.hex_69.Def_RainsStrongConverse_Operators
-- name    : RainsStrongConverse_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:33.501006+00:00
-- url     : https://prove2.me/theorems/0d690e04-942e-5591-810c-60bf41183660
-- title:
--   Finite-dimensional operators: states, pure states, functional calculus, trace norm, partial transpose, $\mathrm{PPT}'(A{:}B)$, maximally entangled vector, separable states
-- statement:
--   A finite-dimensional system $A$ is a finite index type $a$: $H_A=\mathbb C^a$, $|A|$ is the number of indices, operators on $H_A$ are complex $a\times a$ matrices, and the composite system $AB$ is the index type $a\times b$ (Kronecker product). All logarithms are base two.
--
--   * $S(A)$: a **density operator** (state) is positive semidefinite with trace one; a **pure state** is $|\psi\rangle\langle\psi|$ for a unit vector $\psi$.
--   * Functions of Hermitian matrices are defined by the spectral (continuous functional) calculus: $X^p$, $\log_2X$, $\sqrt X$. Negative powers and the logarithm are taken **on the support** (the eigenvalue $0$ is sent to $0$), i.e. generalized inverses.
--   * The **trace norm** is $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$; $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ means $\ker\sigma\subseteq\ker\rho$.
--   * The **partial transpose** on $B$ in the standard product basis is $T_B(X)_{(i,j),(i',j')}=X_{(i,j'),(i',j)}$.
--   * $\mathrm{PPT}'(A{:}B)=\{\tau_{AB}\ge0:\ \|T_B(\tau_{AB})\|_1\le1\}$ (4), (10): positive semidefinite operators, subnormalized but not necessarily states.
--   * The **maximally entangled vector** of Schmidt rank $M$ is $|\Phi_M\rangle=M^{-1/2}\sum_{x}|x\rangle|x\rangle$ on $\mathbb C^M\otimes\mathbb C^M$ (8), in the standard basis.
--   * $\mathrm{SEP}(A{:}B)$: $\rho_{AB}=\sum_xP(x)\rho^x_A\otimes\rho^x_B$ for a probability vector $P$ on a finite set and states $\rho^x_A,\rho^x_B$ (9).
--   * $-\log_2F$ as an extended real number, equal to $+\infty$ at $F\le0$.
--
--   **Formalization Note** Only the standard basis is used for $T_B$ and $\Phi_M$ (the paper fixes some basis; $\|T_B\tau\|_1$ does not depend on the product basis). In (9) a finite index set suffices in finite dimension (Carathéodory). No published definition is reused: the platform's `QuantumInfo` stack bundles states and channels in its own `MState`/`HermitianMat` API with natural logarithms, and the remaining hits are paper bundles with their own conventions.
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Section II-A, Eqs. (4), (7)-(11), p. 3; footnote 2, p. 1

import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace RainsStrongConverse

/-!
# Operators on finite-dimensional systems

Tomamichel, Wilde, Winter, *Strong Converse Rates for Quantum Communication*,
arXiv:1406.2946v4, Section II-A, p. 3 (and footnote 2, p. 1; Eqs. (4), (8), (10)).

A finite-dimensional system `A` is a finite index type `a`; `H_A = ℂ^a`, `|A| = Fintype.card a`,
and operators on `H_A` are complex matrices `Matrix a a ℂ`. The composite system `AB` is the
index type `a × b` (Kronecker product `⊗ₖ`). All logarithms are base two (footnote 2).

Functions of Hermitian matrices are taken with the continuous functional calculus `cfc` over `ℝ`.
With Mathlib's conventions `Real.logb 2 0 = 0` and `0 ^ p = 0` for `p ≠ 0`, `mlog2 X` and
`mpow X p` (`p ≠ 0`, also negative `p`) are the logarithm and powers *taken on the support*
(generalized inverse), as the paper uses them in (36).
-/

variable {a b h : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype h] [DecidableEq h]

/-- `S(A)`: a density operator (quantum state) is positive semidefinite with trace one. -/
def IsDensity (ρ : Matrix h h ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A unit vector `|ψ⟩ ∈ ℂ^h`. -/
def IsUnitVec (ψ : h → ℂ) : Prop :=
  star ψ ⬝ᵥ ψ = 1

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def pureState (ψ : h → ℂ) : Matrix h h ℂ :=
  vecMulVec ψ (star ψ)

/-- A pure state: `|ψ⟩⟨ψ|` for a unit vector `ψ` (equivalently a state of rank one). -/
def IsPure (φ : Matrix h h ℂ) : Prop :=
  ∃ ψ : h → ℂ, IsUnitVec ψ ∧ φ = pureState ψ

/-- Real power `X^p` of a Hermitian matrix, on the support (`0 ^ p = 0` for `p ≠ 0`). -/
def mpow (X : Matrix h h ℂ) (p : ℝ) : Matrix h h ℂ :=
  cfc (fun x : ℝ => x ^ p) X

/-- Base-two logarithm `log₂ X` of a Hermitian matrix, on the support (`log₂ 0 = 0`). -/
def mlog2 (X : Matrix h h ℂ) : Matrix h h ℂ :=
  cfc (fun x : ℝ => Real.logb 2 x) X

/-- Matrix square root `√X` of a positive semidefinite matrix. -/
def msqrt (X : Matrix h h ℂ) : Matrix h h ℂ :=
  cfc Real.sqrt X

/-- Trace norm `‖X‖₁ = tr √(X† X)`. -/
def traceNorm (X : Matrix h h ℂ) : ℝ :=
  (msqrt (Xᴴ * X)).trace.re

/-- Support inclusion `supp ρ ⊆ supp σ` (for Hermitian `ρ, σ`: `ker σ ⊆ ker ρ`). -/
def SuppLE (ρ σ : Matrix h h ℂ) : Prop :=
  ∀ v : h → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- The partial transpose `T_B` on the second factor of `AB`, in the standard (product) basis:
`T_B(|i⟩⟨i'| ⊗ |j⟩⟨j'|) = |i⟩⟨i'| ⊗ |j'⟩⟨j|`, i.e. `T_B(X)_{(i,j),(i',j')} = X_{(i,j'),(i',j)}`. -/
def ptranspose (X : Matrix (a × b) (a × b) ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun p q => X (p.1, q.2) (q.1, p.2)

/-- `PPT′(A:B) = {τ_AB : τ_AB ≥ 0 ∧ ‖T_B(τ_AB)‖₁ ≤ 1}` (Eqs. (4), (10)). Its elements are positive
semidefinite operators of trace at most one (not necessarily states). -/
def PPTprime (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Set (Matrix (a × b) (a × b) ℂ) :=
  {τ | τ.PosSemidef ∧ traceNorm (ptranspose τ) ≤ 1}

/-- The maximally entangled vector of Schmidt rank `M` on `Â B̂ = ℂ^M ⊗ ℂ^M` in the standard
basis, `|Φ_M⟩ = M^{-1/2} Σ_x |x⟩|x⟩` (Eq. (8)). -/
def maxEntVec (M : ℕ) : Fin M × Fin M → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt M)⁻¹ : ℝ) else 0

/-- `SEP(A:B)`: a separable state of `A : B` (Eq. (9)), `ρ_AB = Σ_x P(x) ρ^x_A ⊗ ρ^x_B` with
a finite index set (in finite dimension a countable mixture can be rewritten as a finite one,
Carathéodory). -/
def IsSeparable (ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  ∃ (n : ℕ) (P : Fin n → ℝ) (σ : Fin n → Matrix a a ℂ) (τ : Fin n → Matrix b b ℂ),
    (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ x, IsDensity (σ x)) ∧ (∀ x, IsDensity (τ x)) ∧
    ρ = ∑ x, P x • (σ x ⊗ₖ τ x)

open Classical in
/-- The (EReal) quantity `−log₂ F`, with the value `+∞` at `F ≤ 0` (so `−log₂ 0 = +∞`). -/
def negLog2 (F : ℝ) : EReal :=
  if F ≤ 0 then ⊤ else ((-Real.logb 2 F : ℝ) : EReal)

end RainsStrongConverse


