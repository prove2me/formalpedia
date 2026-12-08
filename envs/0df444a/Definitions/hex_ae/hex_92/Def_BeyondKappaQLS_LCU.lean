-- Prove2me | Definitions.hex_ae.hex_92.Def_BeyondKappaQLS_LCU
-- name    : BeyondKappaQLS_LCU
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:20.715706+00:00
-- url     : https://prove2.me/theorems/ae92c491-e1bc-54d9-8c47-fbf23a8ce68a
-- title:
--   Query circuits for isometries $G_j=U_j(|0\rangle\otimes I)$ and block encodings by linear combination of unitaries
-- statement:
--   The space of $W$ is $\mathbb C^h$. An isometry $G_j$ is a unitary $U_j$ restricted to the span of a set $S_j$ of basis states (for $G_j=U_j(|0\rangle\otimes I)$, the basis states with ancilla $0$), so $G_jG_j^\dagger=U_jP_{S_j}U_j^\dagger$ with $P_S$ the coordinate projection. A query to $G_j$ (resp. $G_j^\dagger$) is one application of $U_j$ (resp. $U_j^\dagger$) to $\mathbb C^h$. An LCU query circuit on $\mathbb C^k\otimes\mathbb C^h$ is a sequence of fixed gates and such queries. The block $(\langle\psi|\otimes I)M(|\psi\rangle\otimes I)$ of an operator $M$ with a unit index state $\psi$ (the paper's $\mathrm{PREP}|0\rangle$) is a block encoding with normalization factor $1$.
--
--   **Formalization Note** This is the query model of the proof of Proposition 13 (p. 35): only the reflection about the ancilla state is controlled, and $U_j$, $U_j^\dagger$ are applied uncontrolled.
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Proposition 13 and its proof (pp. 34-35)

import Mathlib
import Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet

set_option autoImplicit false

/-!
Query circuits for isometries given as `G_j = U_j (|0⟩ ⊗ I)` and block encodings by a linear
combination of unitaries (A. M. Dalzell, J. Li, Y. Su, *Faster quantum linear system solver beyond
the condition number*, arXiv:2607.07691v2, Proposition 13 and its proof, pp. 34-35).

The space of `W` is `ℂ^h` for a finite index type `h`. An isometry `G_j` is given as a unitary
`U_j` on `ℂ^h` restricted to the coordinate subspace spanned by the basis states in `S_j ⊆ h`
(for `G_j = U_j (|0⟩ ⊗ I)` these are the basis states with ancilla `0`); so
`G_j G_j† = U_j P_{S_j} U_j†` with `P_S` the coordinate projection. A query to `G_j` is one
application of `U_j`, a query to `G_j†` one application of `U_j†`, both uncontrolled. The circuit
acts on an index register `Fin k` tensored with `ℂ^h`.
-/

noncomputable section

open Matrix

namespace BeyondKappaQLS

/-- One step of an LCU query circuit on `K × h`. -/
inductive LStep (K h : Type) : Type
  /-- A fixed gate, independent of `U₀`, `U₁`. -/
  | gate (V : Matrix (K × h) (K × h) ℂ)
  /-- An (uncontrolled) application of `U_j` (`adj = false`) or `U_j†` (`adj = true`) to `ℂ^h`. -/
  | call (j : Fin 2) (adj : Bool)

variable {K h : Type} [Fintype K] [DecidableEq K] [Fintype h] [DecidableEq h]

/-- The matrix of one step, given the unitaries `U 0 = U₀` and `U 1 = U₁`. -/
def LStep.toMatrix (U : Fin 2 → Matrix h h ℂ) : LStep K h → Matrix (K × h) (K × h) ℂ
  | .gate V => V
  | .call j adj => Matrix.of fun p q =>
      if p.1 = q.1 then (if adj then (U j)ᴴ else U j) p.2 q.2 else 0

/-- The operator implemented by an LCU query circuit (steps applied left to right). -/
def evalLSteps (steps : List (LStep K h)) (U : Fin 2 → Matrix h h ℂ) : Matrix (K × h) (K × h) ℂ :=
  steps.foldl (fun M s => s.toMatrix U * M) 1

/-- Whether a step is a query `U_j` (`adj = false`) or `U_j†` (`adj = true`). -/
def LStep.isCall (j : Fin 2) (adj : Bool) : LStep K h → Bool
  | .call j' adj' => decide (j' = j) && (adj' == adj)
  | _ => false

/-- The number of queries to `U_j` (`adj = false`) or `U_j†` (`adj = true`). -/
def numCalls (steps : List (LStep K h)) (j : Fin 2) (adj : Bool) : ℕ :=
  steps.countP (LStep.isCall j adj)

/-- The coordinate projection `P_S` onto the span of the basis states in `S`. -/
def coordProj (S : Finset h) : Matrix h h ℂ :=
  Matrix.diagonal fun i => if i ∈ S then 1 else 0

/-- `G G† = U P_S U†` for the isometry `G` = `U` restricted to the coordinate subspace of `S`. -/
def isoProj (U : Matrix h h ℂ) (S : Finset h) : Matrix h h ℂ :=
  U * coordProj S * Uᴴ

/-- The block `(⟨ψ| ⊗ I) M (|ψ⟩ ⊗ I)` of an operator `M` on `K × h` (normalization factor `1`
for a unit vector `ψ`; the paper's `ψ = PREP|0⟩`). -/
def blockOf (ψ : K → ℂ) (M : Matrix (K × h) (K × h) ℂ) : Matrix h h ℂ :=
  Matrix.of fun i j => ∑ a, ∑ b, star (ψ a) * M (a, i) (b, j) * ψ b

end BeyondKappaQLS


