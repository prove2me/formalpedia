-- Prove2me | Definitions.hex_d8.hex_e9.Def_ChanTomoPT_QChan
-- name    : ChanTomoPT_QChan
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:38:48.248586+00:00
-- url     : https://prove2.me/theorems/d8e9ae1a-f0b5-5e5f-9489-7272f95f0a0d
-- title:
--   Superoperators, Kraus maps, isometries, $\mathbf{QChan}^r_{d_1,d_2}$ and $\mathbf{ISO}_{d_1,d_2}$ (Notation 2.1)
-- statement:
--   A superoperator is a linear map $L(\mathbb C^A)\to L(\mathbb C^B)$. The isometry channel of $V$ is $X\mapsto VXV^\dagger$; the Kraus map of $K_1,\dots,K_r$ is $\rho\mapsto\sum_i K_i\rho K_i^\dagger$; $V$ is an isometry if $V^\dagger V=I$.
--
--   $\mathbf{QChan}^r_{d_1,d_2}$ is the set of quantum channels $L(\mathbb C^{d_1})\to L(\mathbb C^{d_2})$ of Kraus rank at most $r$, i.e. the maps $\rho\mapsto\sum_{i=1}^r K_i\rho K_i^\dagger$ with $\sum_i K_i^\dagger K_i=I_{d_1}$; $\mathbf{ISO}_{d_1,d_2}=\mathbf{QChan}^1_{d_1,d_2}$ is the set of isometry channels.
--
--   **Formalization Note** "Kraus rank at most $r$" is encoded by $r$ Kraus operators, zero operators allowed; orthogonalizing or padding passes between this and the paper's representation with $r'\le r$ nonzero orthogonal Kraus operators (the Kraus rank is the rank of the Choi operator, p. 14).
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Notation 2.1, p. 13

import Mathlib

open Matrix

namespace ChanTomoPT

/-!
# Quantum channels of Kraus rank at most `r` (Notation 2.1)

Chen, Girardi, Oufkir, Yu, Zhang, *Quantum channel tomography: optimal bounds and a
Heisenberg-to-classical phase transition*, arXiv:2604.17369v2, §2.1, Notation 2.1, p. 13.

Operators on `ℂ^A` are complex matrices indexed by a finite type `A`; the paper's `ℂ^{d}` is
`A = Fin d`. A linear map `L(ℂ^A) → L(ℂ^B)` (a superoperator) is a `ℂ`-linear map of matrices.
-/

/-- Linear maps `L(ℂ^A) → L(ℂ^B)`; channels and estimates are elements of this type. -/
abbrev Superop (A B : Type) := Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ

/-- The map `X ↦ V X V†` of an operator `V : ℂ^A → ℂ^B`. For an isometry `V` this is the isometry
channel `V(·) = V · V†` of Notation 2.1 (p. 13). -/
def isoChan {A B : Type} [Fintype A] (V : Matrix B A ℂ) : Superop A B where
  toFun X := V * X * Vᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- The Kraus map `ρ ↦ ∑ᵢ Kᵢ ρ Kᵢ†` of a family of `r` operators `Kᵢ : ℂ^A → ℂ^B` (p. 13). -/
noncomputable def krausMap {A B : Type} [Fintype A] {r : ℕ} (K : Fin r → Matrix B A ℂ) :
    Superop A B :=
  ∑ i, isoChan (K i)

/-- An isometry `V : ℂ^A → ℂ^B`, `V†V = I` (p. 13). -/
def IsIsometry {A B : Type} [Fintype B] [DecidableEq A] (V : Matrix B A ℂ) : Prop :=
  Vᴴ * V = 1

/-- `QChan^r_{d1,d2}`: the quantum channels `L(ℂ^{d1}) → L(ℂ^{d2})` (linear CPTP maps) of Kraus
rank at most `r` (Notation 2.1, p. 13).

**Formalization Note.** A channel of Kraus rank at most `r` is exactly a map
`ρ ↦ ∑_{i<r} Kᵢ ρ Kᵢ†` with `∑ᵢ Kᵢ† Kᵢ = I`: the paper's representation has `r′ ≤ r` nonzero,
pairwise orthogonal Kraus operators, and padding with zero operators (or orthogonalizing an
arbitrary family of `r` Kraus operators) passes between the two forms; the Kraus rank is the rank
of the Choi operator (p. 14). Every such map is completely positive and trace preserving. -/
def QChan (r d1 d2 : ℕ) : Set (Superop (Fin d1) (Fin d2)) :=
  {E | ∃ K : Fin r → Matrix (Fin d2) (Fin d1) ℂ, ∑ i, (K i)ᴴ * K i = 1 ∧ E = krausMap K}

/-- `ISO_{d1,d2}`: the isometry channels with input dimension `d1` and output dimension `d2`,
which is `QChan^1_{d1,d2}` (Notation 2.1, p. 13). -/
def ISO (d1 d2 : ℕ) : Set (Superop (Fin d1) (Fin d2)) := QChan 1 d1 d2

end ChanTomoPT


