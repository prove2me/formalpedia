-- Prove2me | Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
-- name    : MeasSmoothPA_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:38.871887+00:00
-- url     : https://prove2.me/theorems/fc5a7e3e-82df-554e-8359-14c3c3d45df9
-- title:
--   Quantum states, the trace norm, the generalised trace norm $\|\cdot\|_+$ (14), $\Pi_\sigma^\perp$, POVMs and measurement channels (11), partial trace, positive and trace-non-increasing maps
-- statement:
--   Throughout, operators act on finite-dimensional Hilbert spaces $\mathbb C^d$ (a finite index set $d$), a composite system $A\otimes E$ is indexed by $A\times E$, and $\otimes$ is the Kronecker product.
--
--   * A **quantum state** is $\rho\ge0$ with $\operatorname{Tr}\rho=1$.
--   * The **Schatten 1-norm** is $\|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X}$.
--   * The **generalised trace norm** (14) is $\|X\|_+=\max_{0\le M\le\mathbb 1}|\operatorname{Tr}MX|=\tfrac12|\operatorname{Tr}X|+\tfrac12\|X\|_1$.
--   * $\Pi_\sigma^\perp$ is the projection onto $\ker\sigma$.
--   * A **measurement channel** (11) with $n$ outcomes is $\mathcal M:X\mapsto\sum_{i=1}^n\operatorname{Tr}(M_iX)|i\rangle\langle i|$ for a POVM: $M_i\ge0$, $\sum_iM_i=\mathbb 1$.
--   * $\operatorname{Tr}_A X_{AB}$ is the partial trace over the first factor.
--   * A linear map $\mathcal E$ is **positive** if it maps $X\ge0$ to $\mathcal E(X)\ge0$, and **trace-non-increasing** if $\operatorname{Tr}\mathcal E(X)\le\operatorname{Tr}X$ for all $X\ge0$ (Lemma 6).
--
--   **Formalization Note** Operators are `Matrix d d ℂ`; square roots and spectral projections are taken by the continuous functional calculus. $\|X\|_+$ is defined by the closed form printed in (14) (valid for the self-adjoint operators the paper uses). The output of $\mathcal M$ is recorded as the vector $i\mapsto\operatorname{Re}\operatorname{Tr}(M_iX)$, the diagonal of the classical output.
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Section II.1, Eqs. (11), (14), pp. 6-7; Π_σ^⊥ in Theorem 2, p. 14; Lemma 6, p. 17

import Mathlib

open Matrix
open scoped Kronecker ComplexOrder

namespace MeasSmoothPA

/-!
# Operators, states, norms, measurements and partial traces

Regula and Tomamichel, *Rethinking quantum smooth entropies: Tight one-shot analysis of quantum
privacy amplification*, arXiv:2603.04493v5, Section II.1, pp. 6-7 (Eqs. (11), (14)) and the
projection `Π_σ^⊥` of Theorem 2, p. 14.

* A finite-dimensional system is a finite index type `d`; operators on it are `Matrix d d ℂ`, and the
  composite system `A ⊗ E` is indexed by `A × E` (Kronecker product `⊗ₖ`).
* `IsState ρ`: `ρ ≥ 0` and `Tr ρ = 1` (a quantum state).
* `traceNorm X = ‖X‖₁ = Tr √(X† X)` (Schatten 1-norm, p. 7).
* `plusNorm X = ‖X‖₊ = ½|Tr X| + ½‖X‖₁` (Eq. (14), p. 7; the paper defines `‖X‖₊` as
  `max_{0 ≤ M ≤ 𝟙} |Tr M X|` and records this closed form for self-adjoint `X` in the same display).
* `kerProj σ = Π_σ^⊥`, the projection onto `ker σ` (p. 13, p. 14).
* `IsPOVM M` and `measMap M X = (Tr M_i X)_{i}`: an `n`-outcome measurement and the
  quantum-to-classical channel `ℳ : X ↦ Σ_i Tr(M_i X)|i⟩⟨i|` of Eq. (11), with the classical output
  written as a vector `Fin n → ℝ`.
* `ptraceFst X_AB = Tr_A X_AB` (partial trace over the first factor).
-/

/-- A quantum state: positive semidefinite with unit trace (p. 6). -/
def IsState {d : Type*} [Fintype d] (ρ : Matrix d d ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The Schatten 1-norm `‖X‖₁ = Tr √(X† X)` (p. 7), the square root by functional calculus. -/
noncomputable def traceNorm {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) : ℝ :=
  (cfc Real.sqrt (Xᴴ * X)).trace.re

/-- The generalised trace norm `‖X‖₊ = ½|Tr X| + ½‖X‖₁` of Eq. (14), p. 7 (equal to
`max_{0 ≤ M ≤ 𝟙} |Tr M X|` for self-adjoint `X`). -/
noncomputable def plusNorm {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) : ℝ :=
  (1 / 2) * ‖X.trace‖ + (1 / 2) * traceNorm X

/-- `Π_σ^⊥`: the orthogonal projection onto the kernel of the self-adjoint operator `σ`
(eigenvalue `0 ↦ 1`, every other eigenvalue `↦ 0`). -/
noncomputable def kerProj {d : Type*} [Fintype d] [DecidableEq d] (σ : Matrix d d ℂ) :
    Matrix d d ℂ :=
  cfc (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) σ

/-- An `n`-outcome POVM on `d`: `M_i ≥ 0` for every `i` and `Σ_i M_i = 𝟙` (Eq. (11), p. 7). -/
def IsPOVM {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ} (M : Fin n → Matrix d d ℂ) : Prop :=
  (∀ i, (M i).PosSemidef) ∧ ∑ i, M i = 1

/-- The measurement channel `ℳ(X) = Σ_i Tr(M_i X)|i⟩⟨i|` of Eq. (11), with its diagonal output
written as the vector `i ↦ Tr(M_i X)` (real part; real for self-adjoint `M_i`, `X`). -/
noncomputable def measMap {d : Type*} [Fintype d] {n : ℕ} (M : Fin n → Matrix d d ℂ)
    (X : Matrix d d ℂ) : Fin n → ℝ :=
  fun i => (M i * X).trace.re

/-- The partial trace over the first factor, `Tr_A X_{AB}`, with entries `Σ_a X_{(a,b),(a,b')}`. -/
def ptraceFst {A B : Type*} [Fintype A] (X : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ a, X (a, b) (a, b')

/-- A linear map `ℰ` between operator spaces is **positive** if it maps positive semidefinite
operators to positive semidefinite operators (Lemma 6, p. 17). -/
def IsPositiveMap {d d' : Type*} [Fintype d] [Fintype d']
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) : Prop :=
  ∀ X : Matrix d d ℂ, X.PosSemidef → (Φ X).PosSemidef

/-- A linear map `ℰ` is **trace-non-increasing** if `Tr ℰ(X) ≤ Tr X` for every `X ≥ 0`
(Lemma 6, p. 17). -/
def IsTraceNonincreasing {d d' : Type*} [Fintype d] [Fintype d']
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) : Prop :=
  ∀ X : Matrix d d ℂ, X.PosSemidef → (Φ X).trace.re ≤ X.trace.re

end MeasSmoothPA


