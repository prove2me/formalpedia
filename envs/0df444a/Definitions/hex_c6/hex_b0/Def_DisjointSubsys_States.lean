-- Prove2me | Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States
-- name    : DisjointSubsys_States
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:04:22.444709+00:00
-- url     : https://prove2.me/theorems/c6b0e0f3-0534-5d97-9422-c8fe53d444ce
-- title:
--   Qudit configurations, reduced states on arbitrary site subsets, purity, trace norm and trace distance
-- statement:
--   The system is $n$ qudits of local dimension $q$, labelled $0,\dots,n-1$; the computational basis of $(\mathbb C^q)^{\otimes n}$ is the set of configurations $x:\{0,\dots,n-1\}\to\{0,\dots,q-1\}$.
--
--   1. A **unit vector** $|\varphi\rangle$ satisfies $\sum_x|\varphi(x)|^2=1$; it is **fully separable** if $|\varphi\rangle=|v_0\rangle\otimes\cdots\otimes|v_{n-1}\rangle$, i.e. $\varphi(x)=\prod_k v_k(x_k)$.
--   2. For an arbitrary set of sites $A$ (not necessarily contiguous) with complement $B$, the basis of subsystem $A$ is the set of configurations of the sites of $A$, so $D_A=q^{|A|}$. The **reduced state** of a vector $|\psi\rangle$ is
--   $$\big(\operatorname{tr}_B|\psi\rangle\langle\psi|\big)_{x,y}=\sum_{z}\psi(x\cup z)\,\overline{\psi(y\cup z)},$$
--   the sum over configurations $z$ of $B$, and $\rho_A(U):=\operatorname{tr}_B(U|\varphi\rangle\langle\varphi|U^\dagger)$.
--   3. The **purity** of $\rho$ is $\operatorname{tr}(\rho^2)$; the **maximally mixed state** on a $D$-dimensional space is $I/D$.
--   4. The **trace norm** (Schatten 1-norm) is $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$, the sum of the singular values, and the **trace distance** is $D(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1$.
--
--   **Formalization Note** Configurations are `Fin n → Fin q`; the basis of $A$ is `A → Fin q` for `A : Finset (Fin n)`, and `merge` glues a configuration of $A$ and one of its complement. The purity is stored as the real part of $\operatorname{tr}(\rho^2)$ (real for Hermitian $\rho$). The square root is Mathlib's `CFC.sqrt` with the Loewner order. These objects duplicate, for subsets of a ring of qudits, the unpublished sister-mission module `SubsysComplexity.Moments.States`, which uses a product basis `ιA × ιB`.
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, p. 22 (notation: ρ_A(U_t) := tr_B(U_t|φ⟩⟨φ|U_t†), Schatten norms, trace distance) and p. 23 (fully separable |φ⟩)

import Mathlib

/-!
# Qudit states, reduced states on arbitrary site subsets, purity and trace distance

Fan, Hunter-Jones, Karch, Kum, Mittal, *Quantum Complexity Dynamics for Disjoint Subsystems*,
arXiv:2609.00126v1, Section 3, pp. 21–22 (notation paragraph).

The `n` qudits of local dimension `q` are labelled `0, …, n − 1`; the computational basis of
`(ℂ^q)^{⊗n}` is the set of configurations `Fin n → Fin q`. A subsystem is an arbitrary subset
`A ⊆ {0, …, n − 1}` (not necessarily contiguous); its basis is `A → Fin q`, so
`D_A = q^{|A|}`. The complement `B` is the set of sites not in `A`.
-/

noncomputable section

namespace DisjointSubsys

open Matrix
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

/-- Computational basis of `n` qudits of local dimension `q`: configurations `Fin n → Fin q`. -/
abbrev Config (q n : ℕ) := Fin n → Fin q

/-- A unit vector of `(ℂ^q)^{⊗n}`: `Σ_x |φ(x)|² = 1`. -/
def IsUnitVec {q n : ℕ} (φ : Config q n → ℂ) : Prop :=
  ∑ x, ‖φ x‖ ^ 2 = 1

/-- A fully separable (product) vector `|φ⟩ = |v_0⟩ ⊗ ⋯ ⊗ |v_{n−1}⟩` (p. 23, "a fully separable
state |φ⟩ on the n qudits"). -/
def IsProductVec {q n : ℕ} (φ : Config q n → ℂ) : Prop :=
  ∃ v : Fin n → Fin q → ℂ, ∀ x : Config q n, φ x = ∏ k, v k (x k)

/-- Glue a configuration `x` of the sites in `A` and a configuration `z` of the sites outside `A`
into a configuration of all `n` sites. -/
def merge {q n : ℕ} (A : Finset (Fin n)) (x : A → Fin q) (z : {k : Fin n // k ∉ A} → Fin q) :
    Config q n :=
  fun k => if h : k ∈ A then x ⟨k, h⟩ else z ⟨k, h⟩

/-- The reduced state `tr_B |ψ⟩⟨ψ|` on the subsystem `A` (with `B` the complement of `A`):
`(tr_B |ψ⟩⟨ψ|)_{x y} = Σ_z ψ(x ∪ z) conj(ψ(y ∪ z))`, the sum over configurations `z` of `B`. -/
def reducedState {q n : ℕ} (A : Finset (Fin n)) (ψ : Config q n → ℂ) :
    Matrix (A → Fin q) (A → Fin q) ℂ :=
  fun x y => ∑ z : ({k : Fin n // k ∉ A} → Fin q), ψ (merge A x z) * conj (ψ (merge A y z))

/-- The state `ρ_A(U) := tr_B(U|φ⟩⟨φ|U†)` of subsystem `A` after the unitary `U` (p. 22). -/
def rhoA {q n : ℕ} (A : Finset (Fin n)) (U : Matrix (Config q n) (Config q n) ℂ)
    (φ : Config q n → ℂ) : Matrix (A → Fin q) (A → Fin q) ℂ :=
  reducedState A (U *ᵥ φ)

/-- The purity `tr(ρ²)` (real part; it is real for Hermitian `ρ`). -/
def purity {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  (ρ * ρ).trace.re

/-- The maximally mixed state `I/D` on a `D = card ι`-dimensional space. -/
def maxMixed (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)

/-- The trace norm (Schatten 1-norm, the sum of the singular values) `‖X‖₁ = tr √(X†X)`. -/
def traceNorm {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  (CFC.sqrt (Xᴴ * X)).trace.re

/-- The trace distance `D(ρ, σ) = ½‖ρ − σ‖₁` (p. 22). -/
def traceDistance {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2

end DisjointSubsys


