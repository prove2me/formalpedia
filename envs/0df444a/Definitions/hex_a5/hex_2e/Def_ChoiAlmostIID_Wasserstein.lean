-- Prove2me | Definitions.hex_a5.hex_2e.Def_ChoiAlmostIID_Wasserstein
-- name    : ChoiAlmostIID_Wasserstein
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:52.621022+00:00
-- url     : https://prove2.me/theorems/a52e7007-bab9-57ce-a65c-d2991d2216bb
-- title:
--   States of entanglement depth at most $\ell$, $\mathrm{SEP}_\ell$, and the quantum Wasserstein norm of order 1 of [29]
-- statement:
--   * $\mathrm{SEP}_\ell(A_1:\dots:A_n)$: the convex hull of the pure states $|\psi\rangle\langle\psi|$ with $|\psi\rangle=\bigotimes_j|\psi_j\rangle_{A_{I_j}}$ for a partition $[n]=I_1\sqcup\dots\sqcup I_M$ with $|I_j|\le\ell$ and unit vectors $|\psi_j\rangle$ (67).
--   * $\|X\|_{W_1}=\frac12\min\{\sum_i\|X^{(i)}\|_1:X=\sum_iX^{(i)},\ X^{(i)}\text{ Hermitian},\ \mathrm{Tr}_{B_i}X^{(i)}=0\}$, the norm of De Palma–Marvian–Trevisan–Lloyd [29] with respect to the sites $B_1,\dots,B_n$.
--
--   **Formalization Note** $W_1$ is valued in $[0,\infty]$ as an infimum, so an operator without such a decomposition (e.g. one with nonzero trace) has norm $\infty$ instead of a junk $0$; differences of states always decompose. $\mathrm{Tr}_{B_i}X=0$ is written entrywise.
-- source:
--   arXiv:2610.00442v1, Eq. (1), p. 4; Proposition 3, Eq. (67), p. 15; reference [29]

import Mathlib
import Definitions.hex_03.hex_72.Def_ChoiAlmostIID_Systems

open Matrix
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-!
# States of bounded entanglement depth and the quantum Wasserstein norm of order 1

Ye, Bergh, Datta, arXiv:2610.00442v1, Eq. (1) (p. 4), Proposition 3, Eq. (67) (p. 15); the
`W₁` norm is that of reference [29] (De Palma, Marvian, Trevisan, Lloyd, *The quantum Wasserstein
distance of order 1*, IEEE Trans. Inf. Theory 67 (2021) 6627), which the paper uses without
restating it.
-/

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Eq. (67), p. 15: a pure state `ψ_{A^n}` that factorizes across a partition
`[n] = I_1 ⊔ ⋯ ⊔ I_M` with `|I_j| ≤ ℓ`: `|ψ⟩ = ⊗_j |ψ_j⟩_{A_{I_j}}` with unit vectors `|ψ_j⟩`. -/
def IsBlockProductPure {n : ℕ} (ℓ : ℕ) (ψ : (Fin n → a) → ℂ) : Prop :=
  IsUnitVec ψ ∧ ∃ (P : Finpartition (Finset.univ : Finset (Fin n))),
    (∀ I ∈ P.parts, I.card ≤ ℓ) ∧
    ∃ φ : (I : Finset (Fin n)) → ((I → a) → ℂ),
      (∀ I ∈ P.parts, IsUnitVec (φ I)) ∧
      ψ = fun x => ∏ I ∈ P.parts, φ I (fun i => x i)

/-- Proposition 3, Eq. (67), p. 15: `SEP_ℓ(A_1 : ⋯ : A_n)`, the states of entanglement depth at
most `ℓ`: the convex hull of the pure states `|ψ⟩⟨ψ|` that factorize over a partition into blocks
of at most `ℓ` sites. -/
def SEP (n ℓ : ℕ) : Set (Matrix (Fin n → a) (Fin n → a) ℂ) :=
  convexHull ℝ {ρ | ∃ ψ : (Fin n → a) → ℂ, IsBlockProductPure ℓ ψ ∧ ρ = ketBra ψ ψ}

/-- `Tr_{Bᵢ} X = 0`: the partial trace of `X ∈ ℒ(B^n)` over site `i` vanishes,
`Σ_z X_{x[i ↦ z], y[i ↦ z]} = 0` for all `x, y`. -/
def PtrSiteZero {n : ℕ} (i : Fin n) (X : Matrix (Fin n → b) (Fin n → b) ℂ) : Prop :=
  ∀ x y : Fin n → b, ∑ z : b, X (Function.update x i z) (Function.update y i z) = 0

/-- The quantum Wasserstein norm of order 1 of [29] (their Definition 7 and Proposition 2), with
respect to the sites `B_1, …, B_n`:
`‖X‖_{W₁} = ½ min{Σᵢ ‖X^{(i)}‖₁ : X = Σᵢ X^{(i)}, X^{(i)} Hermitian, Tr_{Bᵢ} X^{(i)} = 0}`
(for traceless Hermitian `X` this set is nonempty and the minimum is attained). Valued in `ℝ≥0∞`,
so an operator without such a decomposition gets `⊤`, never a junk `0`. -/
noncomputable def W1 {n : ℕ} (X : Matrix (Fin n → b) (Fin n → b) ℂ) : ℝ≥0∞ :=
  ⨅ (D : Fin n → Matrix (Fin n → b) (Fin n → b) ℂ)
    (_ : (∀ i, (D i).IsHermitian ∧ PtrSiteZero i (D i)) ∧ ∑ i, D i = X),
    ENNReal.ofReal ((1 / 2 : ℝ) * ∑ i, WildeQIT.traceNorm (D i))

end ChoiAlmostIID


