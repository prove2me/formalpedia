-- Prove2me | Definitions.hex_d7.hex_f9.Def_ClassicalSimQ_QuantumSpaces
-- name    : ClassicalSimQ_QuantumSpaces
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:54.24428+00:00
-- url     : https://prove2.me/theorems/d7f96a5b-50e3-58ff-8a5d-192440e1a3cc
-- title:
--   States $S_d$ and POVMs $M_{d,n}$ with their Borel σ-algebras
-- statement:
--   For $d\in\mathbb N$, the **state space** is
--   $$
--   S_d=\{\rho\in\mathbb C^{d\times d}:\ \rho\succeq 0,\ \operatorname{tr}\rho=1\},
--   $$
--   and an $n$-outcome **POVM** in dimension $d$ is a tuple $M=(M_1,\dots,M_n)$ of positive semidefinite $d\times d$ matrices with $\sum_b M_b=\mathbb 1_d$; their set is $M_{d,n}$. Both are compact subsets of finite-dimensional spaces of matrices and carry the Borel σ-algebras $\mathcal B(S_d)$, $\mathcal B(M_{d,n})$ of the topology induced by the Hilbert–Schmidt inner product. Quantum theory assigns the outcome probabilities $p_Q(b\mid\rho,M)=\operatorname{tr}(\rho M_b)$.
--
--   These are the inputs of the simulation model (Definition A.1) and of the Bell model (Definition A.3); every measurability requirement of the mission refers to these σ-algebras.
--
--   **Formalization Note** `IsState ρ` is stated for matrices over any finite index type (used for bipartite states on `Fin dA × Fin dB`). `State d` and `POVM d n` are subtypes of `Matrix (Fin d) (Fin d) ℂ` and `Fin n → Matrix (Fin d) (Fin d) ℂ` with the subspace topology (the entrywise topology, equal to the Hilbert–Schmidt topology) and the Borel σ-algebra. POVMs use the published predicate `FuchsVdGraaf.IsPOVM`. Outcomes $[n]$ are `Fin n`.
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, App. A.1, p. 13, Eqs. (41)-(46)

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM

open scoped ComplexOrder

namespace ClassicalSimQ

/-!
# States and POVMs in finite dimension (App. A.1, Eqs. (41)–(46))

C. de Gois, T. S. R. Santos and C. Vieira, *Quantum communication and Bell nonlocality require
infinite classical communication to simulate*, arXiv:2609.04182v1, App. A.1, p. 13.

* A **state** on `ℂ^ι` is a positive semidefinite matrix of trace one (`S_d`, Eq. (43)).
* An `n`-outcome **POVM** in dimension `d` is a tuple `(M_1, …, M_n)` of positive semidefinite
  matrices summing to the identity (`M_{d,n}`, Eqs. (44)–(45)); this is the published predicate
  `FuchsVdGraaf.IsPOVM`.
* Both spaces carry the Borel σ-algebra of the topology of the finite-dimensional space of
  matrices (entrywise topology, which equals the Hilbert–Schmidt topology of Eq. (42)).

**Formalization Note.** Outcomes `[n] = {1, …, n}` are `Fin n = {0, …, n-1}`. A positive
semidefinite complex matrix is Hermitian, so `S_d ⊆ Herm(ℂ^d)` as in Eq. (43).
-/

/-- `ρ` is a quantum state (density matrix) on `ℂ^ι`: positive semidefinite with trace one
(Eq. (43)). -/
def IsState {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The state space `S_d` (Eq. (43)), with the subspace topology of `ℂ^{d×d}`. -/
abbrev State (d : ℕ) : Type := {ρ : Matrix (Fin d) (Fin d) ℂ // IsState ρ}

/-- `S_d` carries its Borel σ-algebra `B(S_d)`. -/
noncomputable instance instMeasurableSpaceState (d : ℕ) : MeasurableSpace (State d) := borel _

instance instBorelSpaceState (d : ℕ) : BorelSpace (State d) := ⟨rfl⟩

/-- The space `M_{d,n}` of `n`-outcome POVMs in dimension `d` (Eq. (45)), with the subspace
topology of `(ℂ^{d×d})^n`. -/
abbrev POVM (d n : ℕ) : Type :=
  {M : Fin n → Matrix (Fin d) (Fin d) ℂ // FuchsVdGraaf.IsPOVM M}

/-- `M_{d,n}` carries its Borel σ-algebra `B(M_{d,n})`. -/
noncomputable instance instMeasurableSpacePOVM (d n : ℕ) : MeasurableSpace (POVM d n) := borel _

instance instBorelSpacePOVM (d n : ℕ) : BorelSpace (POVM d n) := ⟨rfl⟩

end ClassicalSimQ


