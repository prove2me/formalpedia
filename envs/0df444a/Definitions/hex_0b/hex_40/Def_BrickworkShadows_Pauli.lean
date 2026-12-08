-- Prove2me | Definitions.hex_0b.hex_40.Def_BrickworkShadows_Pauli
-- name    : BrickworkShadows_Pauli
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:04.969342+00:00
-- url     : https://prove2.me/theorems/0b402ea2-baa0-56fe-bfd4-c433ebba3eb8
-- title:
--   Pauli labels and operators $W(v)$, weight vector $\mathrm{wt}(v)$, Hilbert–Schmidt product $(A|B)$, $\mathrm{supp}_{LC}(v)$, density matrices
-- statement:
--   The computational basis of $N$ qubits is labelled by $\{0,1\}^N$ and an $N$-qubit operator is a complex $2^N\times2^N$ matrix ($d=2^N$). A single-qubit Pauli label is $(z,x)\in\mathbb F_2^2$, with $W(0,0)=\mathbb 1$, $W(0,1)=X$, $W(1,0)=Z$, $W(1,1)=Y$ (Eq. (2)); for $v=v_1\oplus\cdots\oplus v_N\in\mathbb F_2^{2N}$, $W(v)=W(v_1)\otimes\cdots\otimes W(v_N)$ (Eq. (3)). The weight vector $\mathrm{wt}(v)\in\mathbb F_2^N$ has $\mathrm{wt}(v)_j=0$ iff $v_j=(0,0)$. The Hilbert–Schmidt product is $(A|B)=\mathrm{Tr}(A^\dagger B)$ (Eq. (1)). The local-Clifford support is $\mathrm{supp}_{LC}(v)=\{j:\mathrm{wt}(v)_j\neq0\}$ (p. 10). A density matrix is a positive semidefinite matrix of trace one.
--
--   **Formalization Note** Qubits are `Fin N` (0-based: the paper's qubit $k$ is $k-1$). The tensor product $W(v)$ is written entrywise as $\prod_j W(v_j)_{a_j b_j}$. `wt` is Boolean.
-- source:
--   arXiv:2211.09835v2, Sec. 2.1, Eqs. (1)-(4), pp. 2-3; Sec. 4, p. 10

import Mathlib

/-!
# Pauli labels, Pauli operators, weight vector and the Hilbert–Schmidt product

Arienzo, Heinrich, Roth, Kliesch, *Closed-form analytic expressions for shadow estimation with
brickwork circuits*, arXiv:2211.09835v2, Sec. 2.1, pp. 2-3, Eqs. (1)-(4); Sec. 4, p. 10 (`supp_LC`).

* Qubits are `Fin N` (0-based; the paper's qubit `k` is `k - 1` here); the computational basis of
  `N` qubits is `Fin N → Fin 2`, and an `N`-qubit operator is a complex matrix indexed by it
  (`d = 2^N`).
* A single-qubit Pauli label is `(z, x) ∈ F₂²`, here `Fin 2 × Fin 2`:
  `W(0,0) = 1, W(0,1) = X, W(1,0) = Z, W(1,1) = Y` (Eq. (2)).
* `W v = W(v₁) ⊗ ⋯ ⊗ W(v_N)` (Eq. (3)) for `v : Fin N → Fin 2 × Fin 2` (the paper's
  `v = v₁ ⊕ ⋯ ⊕ v_N ∈ F₂^{2N}`); the tensor product is the product of the entries.
* `wt v j` is the paper's `wt(v)_j`: `false` iff `v_j = (0,0)`.
* `hs A B = Tr(A† B)` is the Hilbert–Schmidt product `(A|B)` (Eq. (1)).
* `suppLC v = {j | wt(v)_j ≠ 0}` (Sec. 4, p. 10; App. A.1, Eq. (47)).
-/

open Matrix
open scoped ComplexOrder

namespace BrickworkShadows

/-- Computational-basis labels of `N` qubits. -/
abbrev Basis (N : ℕ) := Fin N → Fin 2

/-- `N`-qubit operators: complex `2^N × 2^N` matrices indexed by computational-basis labels. -/
abbrev Op (N : ℕ) := Matrix (Basis N) (Basis N) ℂ

/-- Pauli labels `v = v₁ ⊕ ⋯ ⊕ v_N ∈ F₂^{2N}`, with `v_j = (z, x)`. -/
abbrev PauliLabel (N : ℕ) := Fin N → Fin 2 × Fin 2

/-- The single-qubit Pauli operator `W(z, x)` (Eq. (2)): `W(0,0) = 1`, `W(0,1) = X`,
`W(1,0) = Z`, `W(1,1) = Y`. -/
noncomputable def pauli1 (p : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if p = (0, 0) then 1
  else if p = (0, 1) then !![0, 1; 1, 0]
  else if p = (1, 0) then !![1, 0; 0, -1]
  else !![0, -Complex.I; Complex.I, 0]

/-- The `N`-qubit Pauli operator `W(v) = W(v₁) ⊗ ⋯ ⊗ W(v_N)` (Eq. (3)). -/
noncomputable def W {N : ℕ} (v : PauliLabel N) : Op N :=
  fun a b => ∏ j, pauli1 (v j) (a j) (b j)

/-- The weight vector `wt(v) ∈ F₂^N`: `wt(v)_j = false` iff `v_j = (0,0)`, i.e. iff `W(v)` is the
identity on qubit `j`. -/
def wt {N : ℕ} (v : PauliLabel N) (j : Fin N) : Bool := decide (v j ≠ (0, 0))

/-- The Hilbert–Schmidt inner product `(A|B) = Tr(A† B)` (Eq. (1)). -/
noncomputable def hs {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) : ℂ := (Aᴴ * B).trace

/-- The local-Clifford support `supp_LC(v) = {j | wt(v)_j ≠ 0}`. -/
def suppLC {N : ℕ} (v : PauliLabel N) : Finset (Fin N) :=
  Finset.univ.filter fun j => wt v j = true

/-- A density matrix: positive semidefinite with unit trace. -/
def IsDensity {N : ℕ} (ρ : Op N) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

end BrickworkShadows


