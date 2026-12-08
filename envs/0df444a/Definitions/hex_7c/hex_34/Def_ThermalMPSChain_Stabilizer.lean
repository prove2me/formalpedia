-- Prove2me | Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
-- name    : ThermalMPSChain_Stabilizer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:39.876236+00:00
-- url     : https://prove2.me/theorems/7c34d171-1ea1-51bf-843a-d813456a218b
-- title:
--   Pauli strings, stabilizer product states and their cone, separable operators, quasilocal perturbations of the identity
-- statement:
--   1. (Definition 5.1) Paulis $I,\sigma_x,\sigma_y,\sigma_z$ (labels $0,1,2,3$); Pauli strings $P=P_1\otimes\cdots\otimes P_n$. A Pauli string is supported in $[\ell]$ if $P_j=I$ for every $j>\ell$.
--   2. The six single-qubit stabilizer states $|0\rangle,|1\rangle,|\pm\rangle=(|0\rangle\pm|1\rangle)/\sqrt2,|\pm i\rangle=(|0\rangle\pm i|1\rangle)/\sqrt2$ (labels $0,\dots,5$); stabilizer product states $|s\rangle=|s_1\rangle\otimes\cdots\otimes|s_n\rangle$, $s\in S^n$.
--   3. $X$ is a nonnegative combination of stabilizer product states if $X=\sum_{s\in S^n}w_s|s\rangle\langle s|$ with $w_s\ge0$ (Eq. (10)).
--   4. $|s\rangle\langle s|\otimes B$ on $n+1$ qubits: the stabilizer state $s$ on qubit 1, the operator $B$ on qubits $2,\dots,n+1$.
--   5. (Definition 5.3) $O$ is separable if $O=\sum_i w_i|\psi_i\rangle\langle\psi_i|$ (finite sum) with $w_i>0$ and each $|\psi_i\rangle=|\psi_i^{(1)}\rangle\otimes\cdots\otimes|\psi_i^{(n)}\rangle$.
--   6. (Definition 5.2) For $\gamma<1$, $X$ is a quasilocal perturbation of the identity with decay $\gamma$ if $X=I+\sum_{j=1}^nF_j$ with $F_j$ supported in $[1,j]$ and $\|F_j\|\le\gamma^j$.
--
--   **Formalization Note** There are $6^n$ labels, so every finite nonnegative combination of stabilizer product projectors is a combination over all labels.
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Definition 5.1, p. 12; Definitions 5.2-5.3, pp. 12-13; Eq. (10), p. 7

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace ThermalMPSChain

open Classical

/-- Single-qubit Pauli matrices (Definition 5.1): label `0 ↦ I`, `1 ↦ σx`, `2 ↦ σy`, `3 ↦ σz`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- The Pauli string `P = P₁ ⊗ ⋯ ⊗ Pₙ` with labels `p : Fin n → Fin 4`. -/
def pauliString {n : ℕ} (p : Fin n → Fin 4) : Op n := fun x y => ∏ i, pauli (p i) (x i) (y i)

/-- The Pauli string with labels `p` is supported in the prefix `[ℓ]` (1-based sites): every
qubit `j > ℓ` carries the identity. -/
def PauliSupportedIn {n : ℕ} (p : Fin n → Fin 4) (ℓ : ℕ) : Prop := ∀ i : Fin n, ℓ ≤ i.val → p i = 0

/-- The six single-qubit stabilizer states (Definition 5.1, footnote 2): label
`0 ↦ |0⟩`, `1 ↦ |1⟩`, `2 ↦ |+⟩`, `3 ↦ |−⟩`, `4 ↦ |+i⟩`, `5 ↦ |−i⟩`, with
`|±⟩ = (|0⟩ ± |1⟩)/√2` and `|±i⟩ = (|0⟩ ± i|1⟩)/√2`. -/
def stabVec : Fin 6 → Fin 2 → ℂ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  | 3 => ![1 / Real.sqrt 2, -1 / Real.sqrt 2]
  | 4 => ![1 / Real.sqrt 2, Complex.I / Real.sqrt 2]
  | 5 => ![1 / Real.sqrt 2, -Complex.I / Real.sqrt 2]

/-- The projector `|φ⟩⟨φ|` onto the product vector `|φ⟩ = |φ₁⟩ ⊗ ⋯ ⊗ |φₙ⟩`. -/
def productProj {n : ℕ} (φ : Fin n → Fin 2 → ℂ) : Op n :=
  fun x y => ∏ k, φ k (x k) * star (φ k (y k))

/-- The stabilizer product state `|s⟩⟨s| = |s₁⟩⟨s₁| ⊗ ⋯ ⊗ |sₙ⟩⟨sₙ|`, `s ∈ Sⁿ`. -/
def stabProj {n : ℕ} (s : Fin n → Fin 6) : Op n := productProj (fun k => stabVec (s k))

/-- `X` is a nonnegative linear combination of stabilizer product states (Eq. (10)):
`X = ∑_{s ∈ Sⁿ} w_s |s⟩⟨s|` with `w_s ≥ 0`. (There are `6ⁿ` labels, so every finite nonnegative
combination has this form.) -/
def InStabCone {n : ℕ} (X : Op n) : Prop :=
  ∃ w : (Fin n → Fin 6) → ℝ, (∀ s, 0 ≤ w s) ∧ X = ∑ s, (w s : ℂ) • stabProj s

/-- `|s⟩⟨s| ⊗ B` on a chain of `n + 1` qubits: the single-qubit stabilizer state with label `s` on
qubit 1 and the operator `B` on qubits `2, …, n+1`. -/
def pinFirst {n : ℕ} (s : Fin 6) (B : Op n) : Op (n + 1) :=
  fun x y => stabVec s (x 0) * star (stabVec s (y 0)) * B (Fin.tail x) (Fin.tail y)

/-- Definition 5.3 (separable operator): `O = ∑_i w_i |ψ_i⟩⟨ψ_i|`, a finite sum with `w_i > 0` and
every `|ψ_i⟩ = |ψ_i^{(1)}⟩ ⊗ ⋯ ⊗ |ψ_i^{(n)}⟩` a product of single-qubit vectors. -/
def IsSeparable {n : ℕ} (O : Op n) : Prop :=
  ∃ (N : ℕ) (w : Fin N → ℝ) (φ : Fin N → Fin n → Fin 2 → ℂ),
    (∀ i, 0 < w i) ∧ O = ∑ i, (w i : ℂ) • productProj (φ i)

/-- Definition 5.2: `X` is a quasilocal perturbation of the identity with decay `γ < 1`:
`X = I + ∑_{j=1}^n F_j` with `F_j` supported between sites `1` and `j` and `‖F_j‖ ≤ γ^j`. -/
def IsQuasilocalPerturbation {n : ℕ} (γ : ℝ) (X : Op n) : Prop :=
  γ < 1 ∧ ∃ F : ℕ → Op n,
    (∀ j ∈ Finset.Icc 1 n, IsSupportedOn (F j) (prefixSet n j) ∧ opNorm (F j) ≤ γ ^ j) ∧
    X = 1 + ∑ j ∈ Finset.Icc 1 n, F j

end ThermalMPSChain


