-- Prove2me | Definitions.hex_0b.hex_da.Def_FullNonlocality_Antidistinguishable
-- name    : FullNonlocality_Antidistinguishable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:08.624508+00:00
-- url     : https://prove2.me/theorems/0bdae063-29af-537b-8985-1f1faf7af1b9
-- title:
--   Antidistinguishable families and antidistinguishing measurements (Sec. II C, Eqs. (9)-(10), pp. 3-4)
-- statement:
--   A family $\{\rho_i\}_{i\in[n]}$ of operators on $\mathbb C^{\iota}$ is **antidistinguishable** if there is a POVM $\{M_i\}_{i\in[n]}$ with the same index set such that $\operatorname{Tr}[M_i\rho_i]=0$ for every $i$ (p. 3; the "weak" notion, footnote 3).
--
--   A POVM $\{M_j\}_{j\in[k]}$ is an **antidistinguishing measurement** for $\{\rho_i\}_{i\in[n]}$ if every element annihilates some member: for every $j$ there is $i$ with $\operatorname{Tr}[M_j\rho_i]=0$ (Eq. (10)).
--
--   **Formalization Note** The set $\{\rho_i\}$ is an indexed family `Fin n → Matrix ι ι ℂ`. The definition applies to any family of matrices; the paper applies it to states and Theorem 2 to Bob's unnormalized conditional operators (positive multiples of states, or $0$).
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. II C, Eqs. (9)-(10), pp. 3-4

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour

set_option autoImplicit false

open Matrix

/-!
Antidistinguishability (Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. II C,
Eqs. (9)-(10), pp. 3-4).
-/

namespace FullNonlocality

/-- A family `σ 0, …, σ (n−1)` of operators on a finite-dimensional system is antidistinguishable
(p. 3) if some measurement `{M_i}_{i ∈ [n]}` with `n` outcomes has `Tr[M_i σ_i] = 0` for every
`i` (the "weak" notion, footnote 3). -/
def IsAntidistinguishable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (σ : Fin n → Matrix ι ι ℂ) : Prop :=
  ∃ M : Fin n → Matrix ι ι ℂ, IsPOVM M ∧ ∀ i, (M i * σ i).trace = 0

/-- An antidistinguishing measurement (Eq. (10), p. 4) for `σ`: a measurement `{M_j}_{j ∈ [k]}`
each of whose elements annihilates some `σ_i`, i.e. `Tr[M_j σ_i] = 0`. -/
def IsAntidistinguishingMeas {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ}
    (σ : Fin n → Matrix ι ι ℂ) (M : Fin k → Matrix ι ι ℂ) : Prop :=
  IsPOVM M ∧ ∀ j, ∃ i, (M j * σ i).trace = 0

end FullNonlocality


