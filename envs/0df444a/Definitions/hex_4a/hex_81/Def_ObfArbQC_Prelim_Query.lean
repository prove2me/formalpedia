-- Prove2me | Definitions.hex_4a.hex_81.Def_ObfArbQC_Prelim_Query
-- name    : ObfArbQC_Prelim_Query
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:04.516482+00:00
-- url     : https://prove2.me/theorems/4a813ff0-fada-5731-b086-d53f8b3c19cf
-- title:
--   Oracle adversaries with forward and inverse queries in any order, stateful oracles
-- statement:
--   The query model of Theorem 3.7, Lemma 3.19 and Section 4.3. A **$t$-query oracle adversary with queries in any order** holds a query register $\iota$ and a workspace, starts in an arbitrary density operator $\rho_0$, applies arbitrary unitaries $A_0,A_1,\dots,A_t$ before, between and after its $t$ queries, and ends with a binary measurement with accepting effect $E$. Query $j$ is to $\mathcal O$ or to $\mathcal O^\dagger$, as fixed by the adversary.
--
--   The oracle may be **stateful**: it holds a memory register $M$ in an initial state $\sigma_0$ and answers a forward (inverse) query by a superoperator on query register $\otimes$ memory. The acceptance probability is
--   $$\Pr[1\leftarrow\mathcal A^{\mathcal O,\mathcal O^\dagger}]=\mathrm{Re}\,\mathrm{Tr}\big[(E\otimes I_M)\,\rho_t\big],$$
--   where $\rho_t$ is the joint state after the last unitary. A unitary oracle $\mathcal O$ is the stateless case (forward queries apply $\mathcal O$, inverse queries $\mathcal O^\dagger$); the path-recording oracle and ideal functionalities are stateful. A family $(\mathcal A_n)$ makes **polynomially many queries** if $t(n)\le q(n)$ for a polynomial $q$; the adversaries are otherwise computationally unbounded.
--
--   **Formalization Note** Intermediate measurements are deferred (purification), so unitaries and one final effect cover every adversary. The sequence of query directions is part of the adversary.
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Theorem 3.7, p. 15; Lemma 3.18-3.19, pp. 24-25; Section 4.3, pp. 35-37 (PDF 15, 24-25, 35-37)

import Mathlib
import Definitions.hex_50.hex_57.Def_ObfArbQC_Prelim_Quantum

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity MeasureTheory

/-! # Oracle adversaries with forward and inverse queries (Sections 3.1, 3.4, 4.3)

Huang, Tang, arXiv:2601.08969v2, Theorem 3.7 (p. 15), Lemma 3.19 (p. 25), Section 4.3
(pp. 35-37): "for every `t`-query oracle adversary `A` with queries in any order",
`Pr[1 ← A^{O,O†}]`.

A `t`-query oracle adversary is computationally unbounded: it holds a query register `ι` and a
workspace `Fin w`, starts in an arbitrary state, applies arbitrary unitaries between its queries,
makes `t` queries, each to `O` or to `O†` (the sequence of directions is part of the adversary:
"queries in any order"), and ends with a binary measurement. The oracle it talks to may be
**stateful**: a memory register `M` with an initial state, and for each direction a superoperator
on query register ⊗ memory. A unitary oracle `O` is the stateless case; the path-recording oracle
of Lemma 3.19 and the ideal functionalities of Section 4 are stateful. -/

/-- A **`t`-query oracle adversary with queries in any order** on query register `ι`. -/
structure QAdv (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) where
  /-- the size of the workspace -/
  w : ℕ
  /-- the initial state on query register ⊗ workspace -/
  ρ₀ : Op (ι × Fin w)
  dens : IsDensity ρ₀
  /-- the unitaries `A₀, A₁, …, A_t` applied before the first query, between queries and after the
  last query -/
  A : Fin (t + 1) → Matrix.unitaryGroup (ι × Fin w) ℂ
  /-- the direction of each query: `false` queries `O`, `true` queries `O†` -/
  dir : Fin t → Bool
  /-- the accepting effect of the final binary measurement (outcome `1`) -/
  E : Op (ι × Fin w)
  eff : IsEffect E

namespace QAdv

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- `U ⊗ I_M` for an operator `U` on the adversary's registers. -/
def kronMem {α M : Type*} [DecidableEq M] (U : Op α) : Op (α × M) :=
  fun p q => if p.2 = q.2 then U p.1 q.1 else 0

/-- A superoperator `R` on query register ⊗ memory, applied to adversary ⊗ memory (identity on the
workspace). -/
def onQueryMem {w : ℕ} {M : Type*} (R : Superop (ι × M) (ι × M)) :
    Superop ((ι × Fin w) × M) ((ι × Fin w) × M) :=
  fun X p q =>
    R (fun a b => X ((a.1, p.1.2), a.2) ((b.1, q.1.2), b.2)) (p.1.1, p.2) (q.1.1, q.2)

/-- The joint state after the first `j` queries (and the unitary that follows them), when the
oracle is the stateful oracle with memory `M`, initial memory state `σ₀` and responses `R`. -/
def stateAt (A : QAdv ι t) {M : Type} [Fintype M] [DecidableEq M] (σ₀ : Op M)
    (R : Bool → Superop (ι × M) (ι × M)) : ℕ → Op ((ι × Fin A.w) × M)
  | 0 => conjBy (kronMem (A.A 0 : Op (ι × Fin A.w))) (fun p q => A.ρ₀ p.1 q.1 * σ₀ p.2 q.2)
  | j + 1 =>
      if h : j < t then
        conjBy (kronMem (A.A ⟨j + 1, by omega⟩ : Op (ι × Fin A.w)))
          (onQueryMem (R (A.dir ⟨j, h⟩)) (stateAt A σ₀ R j))
      else stateAt A σ₀ R j

/-- `Pr[1 ← A^{O,O†}]` for a stateful oracle `(M, σ₀, R)`: the probability that the final
measurement accepts. -/
def accept (A : QAdv ι t) {M : Type} [Fintype M] [DecidableEq M] (σ₀ : Op M)
    (R : Bool → Superop (ι × M) (ι × M)) : ℝ :=
  ((kronMem (M := M) A.E * stateAt A σ₀ R t).trace).re

/-- The stateless oracle `O` (forward) / `O†` (inverse) on query register ⊗ trivial memory. -/
def unitaryOracle (O : Op ι) : Bool → Superop (ι × Unit) (ι × Unit) :=
  fun b => conjBy (kronMem (if b then Oᴴ else O))

/-- `Pr[1 ← A^{O,O†}]` for a fixed operator `O` (forward queries `O`, inverse queries `O†`). -/
def acceptU (A : QAdv ι t) (O : Op ι) : ℝ := accept A (1 : Op Unit) (unitaryOracle O)

end QAdv

/-- A family `(A_n)_n` of oracle adversaries makes **polynomially many queries** (Lemma 3.19,
Section 4.3: "every `poly(n)`-query oracle adversary"): `t(n) ≤ q(n)` for a polynomial `q`. The
adversaries are otherwise unbounded. -/
def PolyQueries (t : ℕ → ℕ) : Prop := ∃ q : Polynomial ℕ, ∀ n, t n ≤ q.eval n

end ObfArbQC


