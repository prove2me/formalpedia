-- Prove2me | Definitions.hex_2c.hex_83.Def_QObliqueEig_QueryModel
-- name    : QObliqueEig_QueryModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:25.347127+00:00
-- url     : https://prove2.me/theorems/2c83da9a-557e-5459-a613-dd109597727c
-- title:
--   Block encodings and uniform quantum query algorithms with controlled oracle access
-- statement:
--   - `IsBlockEnc U a₀ α ε A`: $U$ is a unitary on $\mathrm{Anc}\times S$ and $\|\alpha(\langle a_0|\otimes I)U(|a_0\rangle\otimes I)-A\|\le\varepsilon$ (spectral norm): $U$ block encodes $A/\alpha$ with normalization factor $\alpha$ and accuracy $\varepsilon$ (exact for $\varepsilon=0$).
--   - `QueryAlg Anc S k`: a quantum query algorithm with $k$ oracle slots (each oracle a matrix on $\mathrm{Anc}\times S$): a finite workspace register $\mathrm{Wk}$ with initial state $w_0$, fixed unitaries $V_0,\dots,V_q$ on $\mathrm{Wk}\times\mathrm{Anc}\times S$, and $q$ query gates; query $i$ applies the oracle of its slot or its adjoint, controlled on the workspace basis states selected by `ctrl i` (identity on the others). The algorithm is data: it does not depend on the matrix or oracle it is run on.
--   - `run alg O` $=V_qG_{q-1}V_{q-1}\cdots V_1G_0V_0$; `count alg j` is the number of queries to slot $j$, `alg.q` the total; `outBlock`/`Encodes` read the block of the output on the all-zero state $(w_0,a_0)$ of workspace and oracle ancilla (on chosen system coordinates $\iota$); `heraldedVec` is $(\langle w_0,a_0|\otimes I)\,\mathrm{run}(O)\,|w_0,a_0,s_0\rangle$; `liftSys O` $=I_{\rm Anc}\otimes O$.
--
--   **Formalization Note** Every algorithmic theorem quantifies an absolute constant first, then the dimension, the oracle ancilla register and the known bounds, then asserts the existence of a `QueryAlg` and only then quantifies over the input matrices and oracles: the circuit is uniform, as the complexity convention on p. 20 requires.
-- source:
--   arXiv:2609.40254v1, block encodings pp. 5–6; complexity convention p. 20

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

open scoped Matrix

/-!
# Block encodings and uniform quantum query algorithms

Access model of the mission *Quantum oblique eigenprojection* (Dalzell and Su,
arXiv:2609.40254v1, pp. 5–6 and 20).

* `ancBlock U a₀` — the block `(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)` of an operator on `Anc × S`.
* `IsBlockEnc U a₀ α ε A` — `U` is unitary and `‖α (⟨a₀|⊗I) U (|a₀⟩⊗I) − A‖ ≤ ε` (spectral norm):
  `U` block encodes `A/α` with normalization factor `α` and accuracy `ε` (exact for `ε = 0`).
* `QueryAlg Anc S k` — a quantum query algorithm with `k` oracle slots, each oracle a matrix on
  `Anc × S`. It has a finite workspace register `Wk` with a distinguished state `w₀`, fixed unitaries
  `V_0, …, V_q` on `Wk × Anc × S` and, between consecutive `V`'s, `q` query gates; query `i` applies
  the oracle of slot `slot i` (or its adjoint if `adj i`) controlled on the workspace basis states
  `w` with `ctrl i w = true` (identity on the others; `ctrl i ≡ true` is an uncontrolled query).
  An algorithm is data fixed in advance: it never depends on the input matrix or the oracle, which
  enter only through `run`.
* `run alg O = V_q G_{q−1} V_{q−1} ⋯ V_1 G_0 V_0` for oracles `O : Fin k → Matrix (Anc × S) (Anc × S) ℂ`.
* `count alg j` — number of queries to slot `j`; `alg.q` is the total number of queries.
* `outBlock alg O ι` — the block of `run alg O` on the all-zero state `(w₀, a₀)` of the workspace and
  oracle-ancilla registers, read on the system coordinates `ι : T → S` (`ι = id` for an output on the
  whole system).
* `liftSys O` — `I_Anc ⊗ O` for an oracle `O` acting on the system only (state preparation).
-/

noncomputable section

namespace QObliqueEig

/-- The block `(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)` of an operator on `Anc × S`. -/
def ancBlock {Anc S : Type*} (U : Matrix (Anc × S) (Anc × S) ℂ) (a₀ : Anc) : Matrix S S ℂ :=
  fun i j => U (a₀, i) (a₀, j)

/-- `U` is an `(α, ε)`-block encoding of `A` (it block encodes `A/α` with normalization factor `α`
and accuracy `ε`, pp. 5–6): `U` is unitary and `‖α (⟨a₀|⊗I) U (|a₀⟩⊗I) − A‖ ≤ ε` in spectral
norm. -/
def IsBlockEnc {Anc S : Type*} [Fintype Anc] [DecidableEq Anc] [Fintype S] [DecidableEq S]
    (U : Matrix (Anc × S) (Anc × S) ℂ) (a₀ : Anc) (α ε : ℝ) (A : Matrix S S ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Anc × S) ℂ ∧ specNorm ((α : ℂ) • ancBlock U a₀ - A) ≤ ε

/-- A quantum query algorithm with `k` oracle slots acting on `Wk × Anc × S`, where each oracle is
a matrix on `Anc × S` (see the module docstring). -/
structure QueryAlg (Anc S : Type) [Fintype Anc] [DecidableEq Anc] [Fintype S] [DecidableEq S]
    (k : ℕ) where
  /-- The workspace register. -/
  Wk : Type
  [instFintype : Fintype Wk]
  [instDecEq : DecidableEq Wk]
  /-- The initial (all-zero) state of the workspace. -/
  w₀ : Wk
  /-- Number of queries. -/
  q : ℕ
  /-- The fixed unitaries `V_0, …, V_q`. -/
  V : Fin (q + 1) → Matrix (Wk × Anc × S) (Wk × Anc × S) ℂ
  V_unitary : ∀ i, V i ∈ Matrix.unitaryGroup (Wk × Anc × S) ℂ
  /-- The oracle slot queried by query `i`. -/
  slot : Fin q → Fin k
  /-- Whether query `i` applies the adjoint of the oracle. -/
  adj : Fin q → Bool
  /-- The workspace basis states on which query `i` acts (control). -/
  ctrl : Fin q → Wk → Bool

attribute [instance] QueryAlg.instFintype QueryAlg.instDecEq

/-- The query gate: `G` on the `Anc × S` registers for the workspace basis states `w` with
`ctrl w = true`, identity for the others. -/
def ctrlGate {Wk Anc S : Type*} [DecidableEq Wk] [DecidableEq Anc] [DecidableEq S]
    (ctrl : Wk → Bool) (G : Matrix (Anc × S) (Anc × S) ℂ) :
    Matrix (Wk × Anc × S) (Wk × Anc × S) ℂ :=
  fun x y => if x.1 = y.1 then
    (if ctrl x.1 then G x.2 y.2 else (if x.2 = y.2 then 1 else 0)) else 0

namespace QueryAlg

variable {Anc S : Type} [Fintype Anc] [DecidableEq Anc] [Fintype S] [DecidableEq S] {k : ℕ}

/-- The unitary `V_q G_{q−1} V_{q−1} ⋯ V_1 G_0 V_0` implemented with the oracles `O`. -/
def run (alg : QueryAlg Anc S k) (O : Fin k → Matrix (Anc × S) (Anc × S) ℂ) :
    Matrix (alg.Wk × Anc × S) (alg.Wk × Anc × S) ℂ :=
  (List.finRange alg.q).foldl
    (fun acc i => alg.V i.succ *
      ctrlGate (alg.ctrl i) (if alg.adj i then (O (alg.slot i))ᴴ else O (alg.slot i)) * acc)
    (alg.V 0)

/-- Number of queries to the oracle slot `j`. -/
def count (alg : QueryAlg Anc S k) (j : Fin k) : ℕ :=
  (Finset.univ.filter (fun i : Fin alg.q => alg.slot i = j)).card

/-- The block `(⟨w₀, a₀| ⊗ I) run(O) (|w₀, a₀⟩ ⊗ I)` read on the system coordinates `ι`. -/
def outBlock {T : Type*} (alg : QueryAlg Anc S k) (O : Fin k → Matrix (Anc × S) (Anc × S) ℂ)
    (a₀ : Anc) (ι : T → S) : Matrix T T ℂ :=
  fun i j => alg.run O (alg.w₀, a₀, ι i) (alg.w₀, a₀, ι j)

/-- The algorithm's output block encodes `X` with normalization factor `α` and accuracy `ε`:
`‖α · outBlock − X‖ ≤ ε` (the output `run O` is unitary whenever the oracles are). -/
def Encodes {T : Type*} [Fintype T] [DecidableEq T] (alg : QueryAlg Anc S k)
    (O : Fin k → Matrix (Anc × S) (Anc × S) ℂ) (a₀ : Anc) (ι : T → S) (α ε : ℝ)
    (X : Matrix T T ℂ) : Prop :=
  specNorm ((α : ℂ) • alg.outBlock O a₀ ι - X) ≤ ε

/-- The heralded output vector `(⟨w₀, a₀| ⊗ I) run(O) |w₀, a₀, s₀⟩` of the algorithm started on the
system basis state `s₀` (its norm is the success amplitude). -/
def heraldedVec (alg : QueryAlg Anc S k) (O : Fin k → Matrix (Anc × S) (Anc × S) ℂ) (a₀ : Anc)
    (s₀ : S) : S → ℂ :=
  fun s => alg.run O (alg.w₀, a₀, s) (alg.w₀, a₀, s₀)

end QueryAlg

/-- `I_Anc ⊗ O` for an operator `O` on the system register. -/
def liftSys {Anc S : Type*} [DecidableEq Anc] (O : Matrix S S ℂ) :
    Matrix (Anc × S) (Anc × S) ℂ :=
  fun x y => if x.1 = y.1 then O x.2 y.2 else 0

end QObliqueEig


