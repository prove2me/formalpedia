-- Prove2me | Definitions.hex_d0.hex_b7.Def_QCircuitGrowth_Rank
-- name    : QCircuitGrowth_Rank
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:16.212612+00:00
-- url     : https://prove2.me/theorems/d0b75628-2fae-5c90-9743-9a359838cae1
-- title:
--   Rank of $dF_k$, regular points $R$ and critical points $R^c$
-- statement:
--   The construction map $F_k$ is the restriction to $SU(4)^{k|B|}$ of a polynomial map on tuples of arbitrary $4\times4$ complex matrices, viewed as a smooth map between real vector spaces. The tangent space of $SU(4)^m$ at $x=(x_1,\dots,x_m)$ is
--
--   $$T_x=\{v : x_t^{\dagger}v_t\in\mathfrak{su}(4)\ \text{for every } t\},$$
--
--   where $\mathfrak{su}(4)$ is the real space of traceless skew-Hermitian $4\times4$ matrices. The **rank of $dF_k$ at $x$** is the real dimension of the image of $T_x$ under the real derivative of $F_k$ at $x$. The **regular points** $R$ are those where this rank equals its maximum over $SU(4)^{k|B|}$, and the **critical points** $R^c$ are those where it is smaller.
--
--   These are the sets of the decomposition in Eq. (11).
--
--   **Formalization Note** The derivative is Mathlib's Fréchet derivative over $\mathbb R$ of the polynomial extension; the maximum rank is a supremum of natural numbers bounded by $32k|B|$, so it is attained.
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Section III, Eq. (11), p. 2

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates

/-!
# Rank of the differential of the construction map; regular and critical points

Zhi Li, *Short Proofs of Linear Growth of Quantum Circuit Complexity*, arXiv:2205.05668v1,
Section III, Eq. (11) (p. 2).

`F_k` is the restriction to `SU(4)^{k|B|}` of the polynomial map `constructMat` on tuples of
arbitrary `4 × 4` complex matrices, viewed as a map between real vector spaces (`constructFlat`).
The tangent space of `SU(4)^m` at `x` is `{v | x_tᴴ v_t ∈ su(4) for every t}`, where `su(4)` is the
real space of traceless skew-Hermitian `4 × 4` matrices. The rank of `dF_k` at `x` is the real
dimension of the image of that tangent space under the real derivative of `constructFlat` at `x`.
`R` (regular points) is where this rank equals its maximum over `SU(4)^{k|B|}`; `Rᶜ` (critical
points) is where it is smaller.
-/

namespace QCircuitGrowth

open Matrix

/-- `constructMat` as a map between real normed spaces of tuples of matrices (entries as
functions). -/
def constructFlat {n : ℕ} (B : Architecture n) (k : ℕ) :
    (Fin (k * B.size) → Fin 4 → Fin 4 → ℂ) → (Qubits n → Qubits n → ℂ) :=
  fun x => constructMat B k fun i => Matrix.of (x i)

/-- The point `x ∈ SU(4)^m` as a tuple of matrix entries. -/
def configFlat {m : ℕ} (x : Config m) : Fin m → Fin 4 → Fin 4 → ℂ :=
  fun i => ((x i : Matrix (Fin 4) (Fin 4) ℂ) : Fin 4 → Fin 4 → ℂ)

/-- The tangent space of `SU(4)^m` at `x`: the real span of the tuples `v` with
`x_tᴴ v_t` traceless skew-Hermitian for every `t` (this set is already a real subspace). -/
noncomputable def tangentSpace {m : ℕ} (x : Config m) :
    Submodule ℝ (Fin m → Fin 4 → Fin 4 → ℂ) :=
  Submodule.span ℝ {v | ∀ t, ((x t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * Matrix.of (v t))ᴴ =
      -((x t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * Matrix.of (v t)) ∧
    ((x t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * Matrix.of (v t)).trace = 0}

/-- The rank of the differential of `F_k` at `x ∈ SU(4)^{k|B|}`: the real dimension of the image of
the tangent space at `x` under the real derivative of `F_k`. -/
noncomputable def rankDF {n : ℕ} (B : Architecture n) (k : ℕ) (x : Config (k * B.size)) : ℕ :=
  Module.finrank ℝ
    ((tangentSpace x).map (fderiv ℝ (constructFlat B k) (configFlat x)).toLinearMap)

/-- The maximal rank of `dF_k` over `SU(4)^{k|B|}` (the ranks are bounded by `32 k |B|`). -/
noncomputable def maxRankDF {n : ℕ} (B : Architecture n) (k : ℕ) : ℕ :=
  ⨆ x : Config (k * B.size), rankDF B k x

/-- `R`: the regular points of `F_k`, where `dF_k` has maximal rank. -/
def regularSet {n : ℕ} (B : Architecture n) (k : ℕ) : Set (Config (k * B.size)) :=
  {x | rankDF B k x = maxRankDF B k}

/-- `Rᶜ`: the critical points of `F_k`, where the rank of `dF_k` is below its maximum. -/
def criticalSet {n : ℕ} (B : Architecture n) (k : ℕ) : Set (Config (k * B.size)) :=
  {x | rankDF B k x < maxRankDF B k}

end QCircuitGrowth


