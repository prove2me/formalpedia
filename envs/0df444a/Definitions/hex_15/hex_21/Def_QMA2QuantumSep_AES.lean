-- Prove2me | Definitions.hex_15.hex_21.Def_QMA2QuantumSep_AES
-- name    : QMA2QuantumSep_AES
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:33.778541+00:00
-- url     : https://prove2.me/theorems/1521403e-73b0-50b0-8772-20bfaf558187
-- title:
--   The Antisymmetric Entangled Subspace problem $\mathsf{AES}_D=(Y_D,N_D)$, $N(D)$ and the oracle $U_P$ (Definition 5.2, Eqs. (7)–(8))
-- statement:
--   - $N(D)=\max\{j\in\mathbb N:(5j-1)^2\le D\}$ (7); $N(D)=0$ for $D<16$. For $j\ge1$, $d_j=5j-1$.
--   - For a fixed rank-one product projector $\psi\otimes\phi$ on $\mathbb C^D\otimes\mathbb C^D$ ($\psi,\phi$ unit vectors): $Y_D=\{(U\otimes V)(\psi\otimes\phi)(U\otimes V)^\dagger:U,V\in U(D)\}$.
--   - $N_D=\bigcup_{j=1}^{N(D)}\{(U\otimes V)\Pi^-_{d_j}(U\otimes V)^\dagger:U,V\in U(D)\}$, with $\Pi^-_{d_j}$ (local dimension $d_j^2\le D$) zero-padded into $\mathbb C^D\otimes\mathbb C^D$ along the fixed embedding.
--   - For a projector $P$ on $\mathbb C^D\otimes\mathbb C^D$, the oracle $U_P=|0\rangle\langle0|\otimes I+|1\rangle\langle1|\otimes(I-2P)$ on $\mathbb C^2\otimes\mathbb C^D\otimes\mathbb C^D$ (8).
--   - $\mathsf{AES}_D=(Y_D,N_D)$ is the promise problem of deciding, with oracle access to $U_P$, whether $P\in Y_D$ or $P\in N_D$.
--
--   **Formalization Note** $N(D)$ is `Nat.findGreatest` below $D$ (every admissible $j$ is $\le D$); natural-number subtraction affects only $j=0$. The control qubit is indexed by `Bool` with `false` $=|0\rangle$.
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Eq. (7), p. 13; Definition 5.2 and Eq. (8), p. 14

import Mathlib
import Definitions.hex_f4.hex_e7.Def_QMA2QuantumSep_Projectors

set_option autoImplicit false

open Matrix

/-!
The Antisymmetric Entangled Subspace problem `AES_D` and its oracle `U_P` (arXiv:2609.02865v1,
Eq. (7), p. 13; Definition 5.2 and Eq. (8), p. 14).
-/

namespace QMA2QuantumSep

/-- `N(D) = max{j ∈ ℕ : (5j − 1)² ≤ D}`, Eq. (7), p. 13.

**Formalization Note** `Nat.findGreatest P D` is the largest `j ≤ D` with `P j` (every `j` with
`(5j − 1)² ≤ D` satisfies `j ≤ D`, so the bound loses nothing). At `j = 0` the natural-number
subtraction gives `(0)² = 0 ≤ D`, which only concerns the value `0`; for `j ≥ 1` the subtraction is
exact. Hence `N(D) = 0` for `D < 16` and `N(D) = ⌊(√D + 1)/5⌋` otherwise. -/
def NAES (D : ℕ) : ℕ := Nat.findGreatest (fun j => (5 * j - 1) ^ 2 ≤ D) D

/-- `d_j = 5j − 1` (p. 14), used for `j ≥ 1`. -/
def dAES (j : ℕ) : ℕ := 5 * j - 1

/-- The YES instances of `AES_D` (Definition 5.2, p. 14) for the fixed rank-one product projector
`ψ ⊗ ϕ` on `ℂ^D ⊗ ℂ^D` (`ψ, ϕ` unit vectors):
`Y_D = {(U ⊗ V)(ψ ⊗ ϕ)(U ⊗ V)† : U, V ∈ U(D)}`. -/
def yesAES {D : ℕ} (ψ ϕ : Fin D → ℂ) : Set (Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :=
  {P | ∃ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∃ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
    P = luConj U V (prodProj ψ ϕ)}

/-- The NO instances of `AES_D` (Definition 5.2, p. 14):
`N_D = ⋃_{j=1}^{N(D)} {(U ⊗ V) Π⁻_{d_j} (U ⊗ V)† : U, V ∈ U(D)}`, where `Π⁻_{d_j}` (local dimension
`d_j² ≤ D`) is zero-padded into `ℂ^D ⊗ ℂ^D` along the fixed embedding `padOp`. -/
noncomputable def noAES (D : ℕ) : Set (Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :=
  {P | ∃ j : ℕ, 1 ≤ j ∧ j ≤ NAES D ∧
    ∃ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∃ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
      P = luConj U V (padOp (dAES j) D (piMinus (dAES j)))}

/-- The oracle `U_P = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (I − 2P)` on `ℂ² ⊗ ℂ^D ⊗ ℂ^D`, Eq. (8), p. 14 (the
control qubit is indexed by `Bool`, `false` = `|0⟩`). -/
noncomputable def oracleU {D : ℕ} (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Matrix (Bool × (Fin D × Fin D)) (Bool × (Fin D × Fin D)) ℂ :=
  Matrix.kroneckerMap (· * ·) (Matrix.single false false (1 : ℂ)) (1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) +
    Matrix.kroneckerMap (· * ·) (Matrix.single true true (1 : ℂ)) (1 - (2 : ℂ) • P)

end QMA2QuantumSep


