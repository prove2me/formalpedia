-- Prove2me | Definitions.hex_1b.hex_fb.Def_QNICNoGo_Linear
-- name    : QNICNoGo_Linear
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:53.910625+00:00
-- url     : https://prove2.me/theorems/1bfb9c6e-e8ec-5f88-b19c-bac17fa551a2
-- title:
--   Finite-dimensional quantum information: linear maps, complete positivity, channels, trace and diamond norms, the CP order, the Jordan–Hahn positive part, $\Phi^+$
-- statement:
--   Registers are finite-dimensional; an operator on a register $A$ is an element of $L(A)$, a square complex matrix indexed by a finite basis of $A$, and the tensor product of registers is the product of their bases (the Kronecker product of operators).
--
--   1. A **linear map** $N:L(A)\to L(B)$ is a $\mathbb C$-linear map of operator spaces. $N\otimes 1_E$ acts on $L(A\otimes E)$ blockwise; $\mathrm{Tr}_E$ is the partial trace; $X\mapsto VXV^\dagger$ is conjugation by a (rectangular) matrix $V$.
--   2. $N$ is **completely positive** if $N\otimes 1_E$ maps positive semidefinite operators to positive semidefinite operators for every finite-dimensional $E$; a **channel** is a completely positive trace-preserving map and a **subchannel** a completely positive trace-nonincreasing map. The **CP order** is $N_1\le N_2$ iff $N_2-N_1$ is completely positive.
--   3. The **trace norm** is $\|X\|_1=\mathrm{Tr}\sqrt{X^\dagger X}$ and the **diamond norm** is
--   $$\|N\|_\diamond=\sup_{0\ne X\in L(A\otimes E)}\frac{\|(N\otimes 1_E)(X)\|_1}{\|X\|_1},\qquad E\cong A.$$
--   4. **Definition 2.2.** For a Hermitian $X=\sum_k\lambda_k\Pi_k$ the Jordan–Hahn decomposition is $X_+=\sum_{\lambda_k>0}\lambda_k\Pi_k$, $X_-=\sum_{\lambda_k<0}(-\lambda_k)\Pi_k$.
--   5. $|\Phi^+\rangle=|A|^{-1/2}\sum_x|x\rangle|x\rangle$ is the maximally entangled state on two copies of $A$; an **effect** is $0\le M\le 1$; a **density matrix** is positive semidefinite with unit trace.
--   6. The Heisenberg dual $N^\dagger$ of $N$ is characterized by $\mathrm{Tr}[N^\dagger(Y)X]=\mathrm{Tr}[YN(X)]$.
--
--   These are the standing notions of Sections 2–5 of the paper.
--
--   **Formalization Note** The supremum defining $\|\cdot\|_\diamond$ is taken over all $X$, the term $X=0$ contributing $0/0=0$, which does not change the supremum; the set of ratios is bounded, so the real supremum is the true one. $X_\pm$ are written with an eigenbasis, $X_+=U\,\mathrm{diag}(\max(\lambda_i,0))\,U^\dagger$, which is the same operator as the spectral sum of Definition 2.2.
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, §2, pp. 7–8, Definition 2.2 (p. 7), §2.1 (pp. 7–8)

import Mathlib

set_option autoImplicit false

open scoped Matrix ComplexOrder

/-! # Finite-dimensional quantum information (Spooner–Tromanhauser, arXiv:2609.38387v1, §2, §2.1, pp. 7–8)

Registers are finite index types `a`; an operator on a register is a matrix `Matrix a a ℂ`
(`L(A)` in the paper). A linear map `L(A) → L(B)` is a `ℂ`-linear map between matrix spaces.
All registers are finite-dimensional, as in the paper (p. 7). Tensor products of registers are
products of index types, and the Kronecker product `⊗ₖ` is the tensor product of operators. -/

noncomputable section

namespace QNICNoGo

open Matrix

/-- A linear map `L(A) → L(B)` between operator spaces. -/
abbrev LMap (a b : Type) := Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ

/-- The entry functional `X ↦ X i j`. -/
def entryL {a b : Type} (i : a) (j : b) : Matrix a b ℂ →ₗ[ℂ] ℂ where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A linear map into a matrix space, given by its entry functionals. -/
def matOfLin {V : Type} [AddCommMonoid V] [Module ℂ V] {b c : Type}
    (L : b → c → (V →ₗ[ℂ] ℂ)) : V →ₗ[ℂ] Matrix b c ℂ where
  toFun v := Matrix.of fun i j => L i j v
  map_add' u v := by ext i j; simp
  map_smul' s v := by ext i j; simp

/-- The block `X_{(·,e₁),(·,e₂)}` of an operator on `A ⊗ E`, as an operator on `A`. -/
def blkR {a e : Type} (e₁ e₂ : e) : Matrix (a × e) (a × e) ℂ →ₗ[ℂ] Matrix a a ℂ :=
  matOfLin fun x y => entryL (x, e₁) (y, e₂)

/-- The block `X_{(e₁,·),(e₂,·)}` of an operator on `E ⊗ A`, as an operator on `A`. -/
def blkL {a e : Type} (e₁ e₂ : e) : Matrix (e × a) (e × a) ℂ →ₗ[ℂ] Matrix a a ℂ :=
  matOfLin fun x y => entryL (e₁, x) (e₂, y)

/-- `N ⊗ 1_E : L(A ⊗ E) → L(B ⊗ E)`, the map `N` acting on the first factor. -/
def ampR {a b : Type} (N : LMap a b) (e : Type) : LMap (a × e) (b × e) :=
  matOfLin fun i j => (entryL i.1 j.1).comp (N.comp (blkR i.2 j.2))

/-- `1_E ⊗ N : L(E ⊗ A) → L(E ⊗ B)`, the map `N` acting on the second factor. -/
def ampL (e : Type) {a b : Type} (N : LMap a b) : LMap (e × a) (e × b) :=
  matOfLin fun i j => (entryL i.2 j.2).comp (N.comp (blkL i.1 j.1))

/-- The tensor product `N₁ ⊗ N₂` of two linear maps. -/
def tensorMap {a₁ b₁ a₂ b₂ : Type} (N₁ : LMap a₁ b₁) (N₂ : LMap a₂ b₂) :
    LMap (a₁ × a₂) (b₁ × b₂) :=
  ampL b₁ N₂ ∘ₗ ampR N₁ a₂

/-- The conjugation `X ↦ V X V†` by a (rectangular) matrix `V`. -/
def conjL {a b : Type} [Fintype a] (V : Matrix b a ℂ) : LMap a b where
  toFun X := V * X * Vᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Left multiplication `X ↦ P X` by a fixed operator `P` (used for `Tr_E[(P ⊗ 1) Y]`). -/
def mulLeftL {a : Type} [Fintype a] (P : Matrix a a ℂ) : LMap a a where
  toFun X := P * X
  map_add' X Y := by simp [Matrix.mul_add]
  map_smul' c X := by simp [Matrix.mul_smul]

/-- Relabelling of a register along an equivalence of index types. -/
def rei {a b : Type} (σ : a ≃ b) : LMap a b :=
  (Matrix.reindexLinearEquiv ℂ ℂ σ σ).toLinearMap

/-- The partial trace `Tr_E : L(A ⊗ E) → L(A)` over the second factor. -/
def ptr2 {a e : Type} [Fintype e] : LMap (a × e) a :=
  matOfLin fun i j => ∑ k : e, entryL (i, k) (j, k)

/-- The partial trace `Tr_E : L(E ⊗ A) → L(A)` over the first factor. -/
def ptr1 {e a : Type} [Fintype e] : LMap (e × a) a :=
  matOfLin fun i j => ∑ k : e, entryL (k, i) (k, j)

/-- Appending a fixed operator `τ` on a new register: `X ↦ X ⊗ τ`. -/
def appendR {a e : Type} (τ : Matrix e e ℂ) : LMap a (a × e) :=
  matOfLin fun i j => τ i.2 j.2 • entryL i.1 j.1

/-- Prepending a fixed operator `τ` on a new register: `X ↦ τ ⊗ X`. -/
def prependL {e a : Type} (τ : Matrix e e ℂ) : LMap a (e × a) :=
  matOfLin fun i j => τ i.1 j.1 • entryL i.2 j.2

/-- The trace functional as a linear map into the one-dimensional operator space `L(ℂ)`
(the register `Unit`): `X ↦ Tr[X]`. -/
def trL {a : Type} [Fintype a] : LMap a Unit :=
  matOfLin fun _ _ => ∑ k : a, entryL k k

/-- The rank-one operator `|i⟩⟨j|`. -/
def ketbra {a : Type} [DecidableEq a] (i j : a) : Matrix a a ℂ := Matrix.single i j 1

/-- The pure-state projector `|v⟩⟨v|` of a vector `v`. -/
def proj {a : Type} (v : a → ℂ) : Matrix a a ℂ := Matrix.vecMulVec v (star v)

/-! ## Positivity, channels and the completely positive order (pp. 7–8) -/

/-- `0 ≤ M ≤ 1`: a binary-measurement effect (p. 8). -/
def IsEffect {a : Type} [Fintype a] [DecidableEq a] (M : Matrix a a ℂ) : Prop :=
  M.PosSemidef ∧ (1 - M).PosSemidef

/-- An orthogonal projector: Hermitian and idempotent. -/
def IsProj {a : Type} [Fintype a] (P : Matrix a a ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- A density matrix: positive semidefinite with unit trace (p. 7). -/
def IsDensity {a : Type} [Fintype a] (ρ : Matrix a a ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Complete positivity: `N ⊗ 1_E` maps positive semidefinite operators to positive semidefinite
operators for every finite-dimensional register `E`. -/
def IsCP {a b : Type} (N : LMap a b) : Prop :=
  ∀ (e : Type) [Fintype e] [DecidableEq e] (X : Matrix (a × e) (a × e) ℂ),
    X.PosSemidef → (ampR N e X).PosSemidef

/-- Trace preservation: `Tr[N(X)] = Tr[X]` for every operator `X`. -/
def IsTP {a b : Type} [Fintype a] [Fintype b] (N : LMap a b) : Prop :=
  ∀ X : Matrix a a ℂ, (N X).trace = X.trace

/-- Trace non-increase on positive operators: `Tr[N(X)] ≤ Tr[X]` for `X ≥ 0`. -/
def IsTNI {a b : Type} [Fintype a] [Fintype b] (N : LMap a b) : Prop :=
  ∀ X : Matrix a a ℂ, X.PosSemidef → (N X).trace.re ≤ X.trace.re

/-- A quantum channel: completely positive and trace preserving (p. 8). -/
def IsChannel {a b : Type} [Fintype a] [Fintype b] (N : LMap a b) : Prop :=
  IsCP N ∧ IsTP N

/-- A subchannel: completely positive and trace non-increasing (p. 8). -/
def IsSubchannel {a b : Type} [Fintype a] [Fintype b] (N : LMap a b) : Prop :=
  IsCP N ∧ IsTNI N

/-- The completely positive order (p. 8, before Theorem 3): `N₁ ≤ N₂` iff `N₂ − N₁` is
completely positive. -/
def cpLE {a b : Type} (N₁ N₂ : LMap a b) : Prop :=
  IsCP (N₂ - N₁)

/-! ## Norms (p. 7–8) -/

/-- The trace norm `‖X‖₁ = Tr √(X†X)`: the sum of the singular values of `X`. -/
def traceNorm {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- The diamond norm (p. 8): `‖N‖⋄ = sup_{X ≠ 0} ‖(N ⊗ 1_E)(X)‖₁ / ‖X‖₁` with `E ≅ A`. The
supremum is over all `X ∈ L(A ⊗ A)`; the term `X = 0` contributes `0/0 = 0`, which does not
change the supremum, and the set of ratios is bounded (finite dimension), so `⨆` is the true
supremum. -/
def dnorm {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (N : LMap a b) : ℝ :=
  ⨆ X : Matrix (a × a) (a × a) ℂ, traceNorm (ampR N a X) / traceNorm X

/-- **Definition 2.2** (p. 7). The positive part `X₊ = ∑_{k : λ_k > 0} λ_k Π_k` of a Hermitian
operator `X = ∑_k λ_k Π_k` in its Jordan–Hahn decomposition, written with an eigenbasis:
`X₊ = U diag(max(λ_i, 0)) U†` where `X = U diag(λ_i) U†`. -/
def posPart {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ) (hX : X.IsHermitian) :
    Matrix a a ℂ :=
  (hX.eigenvectorUnitary : Matrix a a ℂ) *
    Matrix.diagonal (fun i => ((max (hX.eigenvalues i) 0 : ℝ) : ℂ)) *
    star (hX.eigenvectorUnitary : Matrix a a ℂ)

/-- The negative part `X₋ = ∑_{k : λ_k < 0} (−λ_k) Π_k` (Definition 2.2, p. 7). -/
def negPart {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ) (hX : X.IsHermitian) :
    Matrix a a ℂ :=
  (hX.eigenvectorUnitary : Matrix a a ℂ) *
    Matrix.diagonal (fun i => ((max (-hX.eigenvalues i) 0 : ℝ) : ℂ)) *
    star (hX.eigenvectorUnitary : Matrix a a ℂ)

/-- The maximally entangled state `|Φ⁺⟩⟨Φ⁺|` on two copies of a register `a` (p. 8):
`|Φ⁺⟩ = |a|^{-1/2} ∑_x |x⟩|x⟩`. -/
def phiPlus (a : Type) [Fintype a] [DecidableEq a] : Matrix (a × a) (a × a) ℂ :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then ((Fintype.card a : ℂ))⁻¹ else 0

/-- The Heisenberg-picture dual `N†` of a linear map, characterized by
`Tr[N†(Y) X] = Tr[Y N(X)]` for all `X`: `N†(Y)_{ij} = Tr[Y N(|j⟩⟨i|)]`. -/
def heis {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] (N : LMap a b)
    (Y : Matrix b b ℂ) : Matrix a a ℂ :=
  Matrix.of fun i j => (Y * N (Matrix.single j i 1)).trace

end QNICNoGo


