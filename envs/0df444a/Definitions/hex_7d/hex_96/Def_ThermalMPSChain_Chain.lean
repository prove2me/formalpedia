-- Prove2me | Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
-- name    : ThermalMPSChain_Chain
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:42.368282+00:00
-- url     : https://prove2.me/theorems/7d96d2aa-bffb-538e-9d12-85de0c520b50
-- title:
--   Qubit chain operators, operator norm, site intervals, support of an operator, nested commutators
-- statement:
--   Open chain of $n$ qubits, $\mathcal H=\bigotimes_{j=1}^n\mathbb C^2$ (p. 12).
--
--   1. Operators are $2^n\times2^n$ complex matrices indexed by computational-basis configurations $b\in\{0,1\}^n$; site $j\in[n]=\{1,\dots,n\}$ of the paper is the index $j-1$. Vectors carry the Euclidean norm; $|\psi\rangle\langle\psi|$ is the rank-one operator.
--   2. $\|A\|$ is the operator (spectral) norm.
--   3. $[a,b]=\{a,\dots,b\}$ (1-based sites, clipped to $[n]$, empty if $b<a$); $[\ell]=[1,\ell]$, $[0]=\emptyset$.
--   4. $O$ is supported on $S\subseteq[n]$ if $O=O_S\otimes I_{[n]\setminus S}$ for some operator $O_S$ on the qubits of $S$.
--   5. Nested commutator: $[A,B]_0=B$, $[A,B]_\tau=[A,[A,B]_{\tau-1}]$ (p. 22).
--
--   **Formalization Note** "$O$ is supported on $S$" is the matrix identity $O_{xy}=(O_S)_{x|_S,y|_S}$ if $x,y$ agree off $S$ and $0$ otherwise.
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Section 5.1, p. 12; Lemma 8.5, p. 22

import Mathlib

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace ThermalMPSChain

open Classical

/-- Computational-basis configurations `b = (b₁, …, bₙ) ∈ {0,1}ⁿ` of an open chain of `n` qubits.
Site `j` of the paper (`j ∈ [n] = {1, …, n}`) is the index `j - 1 : Fin n`. -/
abbrev Config (n : ℕ) := Fin n → Fin 2

/-- Operators on the chain Hilbert space `(ℂ²)^{⊗n}`, as matrices in the computational basis. -/
abbrev Op (n : ℕ) := Matrix (Config n) (Config n) ℂ

/-- Vectors of `(ℂ²)^{⊗n}` with the Euclidean (ℓ²) norm. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Config n)

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def ketbra {n : ℕ} (ψ : Vec n) : Op n := fun x y => ψ x * star (ψ y)

/-- Operator norm `‖A‖` (the spectral norm: the norm of `A` acting on `ℓ²`). -/
def opNorm {n : ℕ} (A : Op n) : ℝ := ‖Matrix.toEuclideanCLM (n := Config n) (𝕜 := ℂ) A‖

/-- The paper's site interval `[a, b] = {a, a+1, …, b}` (1-based site labels), clipped to the
chain `[n]`; it is empty when `b < a`. -/
def siteSet (n a b : ℕ) : Set (Fin n) := {i | a ≤ i.val + 1 ∧ i.val + 1 ≤ b}

/-- The prefix `[ℓ] = {1, …, ℓ}` of the chain (clipped to `[n]`), with `[0] = ∅`. -/
def prefixSet (n ℓ : ℕ) : Set (Fin n) := siteSet n 1 ℓ

/-- `O` is supported on `S ⊆ [n]`: `O = O_S ⊗ I_{[n]∖S}` for an operator `O_S` on the qubits of
`S` (p. 12 of the paper). -/
def IsSupportedOn {n : ℕ} (O : Op n) (S : Set (Fin n)) : Prop :=
  ∃ OS : Matrix (S → Fin 2) (S → Fin 2) ℂ, ∀ x y : Config n,
    O x y = if (∀ i, i ∉ S → x i = y i) then OS (fun i : S => x i) (fun i : S => y i) else 0

/-- Nested commutator `[A, B]_0 = B`, `[A, B]_τ = [A, [A, B]_{τ-1}]` (p. 22). -/
def nestedComm {n : ℕ} (A B : Op n) : ℕ → Op n
  | 0 => B
  | τ + 1 => A * nestedComm A B τ - nestedComm A B τ * A

end ThermalMPSChain


