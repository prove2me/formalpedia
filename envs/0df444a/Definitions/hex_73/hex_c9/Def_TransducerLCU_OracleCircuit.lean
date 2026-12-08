-- Prove2me | Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
-- name    : TransducerLCU_OracleCircuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:32.063626+00:00
-- url     : https://prove2.me/theorems/73c96507-ea1a-52ba-9f99-035b0f9effc6
-- title:
--   Oracle circuits, oracle calls and query counts; $G_LO_{L-1}\cdots O_0G_0$ and $V_{L-1}\cdots V_0$
-- statement:
--   The query model of the paper: only oracle calls are counted, every oracle-independent unitary is free (Section 2.1, p. 10).
--
--   An **oracle circuit** for a family of oracles $O_i$ (oracle $i$ acting on a finite space $X_i$) and a system register is a finite list of steps on $\mathrm{ancilla}\otimes\mathrm{system}$, the ancilla having a distinguished state $|0\rangle$. A step is either a fixed unitary gate (free), or one **call** of oracle $i$: after a fixed relabelling of basis states identifying the register with $X_i\otimes\mathbb C^n$, apply $\sum_z|z\rangle\langle z|\otimes M_z$, where $M_z$ is $O_i$ or $O_i^\dagger$ when a fixed predicate $\mathrm{ctrl}(z)$ holds and $I$ otherwise. This covers the oracle, its adjoint, $O_i\otimes I$ and controlled versions, each counting **one** query.
--
--   The circuit is built from public data and **instantiated** at hidden oracles by substitution. Its query count is the number of call steps, and the calls to oracle $i$ are counted separately. A circuit is a block-encoding at an instance when its instantiated unitary is one, with ancilla start and post-selection state $|0\rangle$.
--
--   $\mathrm{circuitProd}(G,O)=G_LO_{L-1}G_{L-1}\cdots G_1O_0G_0$ and $\mathrm{orderedProd}(V)=V_{L-1}\cdots V_1V_0$.
-- source:
--   arXiv:2609.40073v1, Section 2.1, p. 10; Sections 3.2 and 5, pp. 21-24, 31, 35

import Mathlib
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding

open Matrix

noncomputable section

namespace TransducerLCU

/-!
# Oracle circuits, oracle calls and query counts

arXiv:2609.40073v1, query model of Sections 2.1, 3.2 and 5 (pp. 10, 21–24, 31, 35).

The paper counts only calls to oracles; every oracle-independent unitary is free (Section 2.1,
p. 10: "the query complexity is counted as the number of queries to the primitive oracles"). An
**oracle circuit** for a family of oracles `O i` (`i : ι`, `O i` acting on the finite space `X i`)
and a system register `Sys` is a finite list of steps on `Anc × Sys`, where the ancilla register
`Anc = Fin (nAnc + 1)` (any positive dimension) starts and is post-selected in `0`. A step is
either

* a **gate**: any fixed unitary on `Anc × Sys` (oracle-independent, free), or
* a **call** of oracle `i`: after identifying `Anc × Sys` with `X i × Fin n` by a fixed bijection
  of basis states, apply `Σ_z |z⟩⟨z| ⊗ (O_i^{(†)} if ctrl z else I)`. This is one query; it covers
  the oracle itself, its adjoint (`adj = true`), `O ⊗ I`, and controlled versions (the control is a
  basis predicate on the spectator register).

The circuit is a term built from public data only; it is **instantiated** at hidden oracles by
substituting them (`eval`). The query count is the number of call steps (`queryCount`), and
`callsTo i` counts the calls of oracle `i`. `circuitProd G O = G_L O_{L−1} G_{L−1} ⋯ G_1 O_0 G_0`
is the product of a gate sequence interleaved with `L` operators, and `orderedProd V = V_{L−1} ⋯ V_0`.
-/

/-- `Σ_z |z⟩⟨z| ⊗ M_z` on `Y × Z` with `M_z = M^{(†)}` (adjoint if `adj`) when `ctrl z`, else `I`:
one (possibly adjoint, possibly controlled, possibly tensored with `I`) call of `M`. -/
def controlledCall {Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z] (adj : Bool)
    (ctrl : Z → Bool) (M : Matrix Y Y ℂ) : Matrix (Y × Z) (Y × Z) ℂ :=
  fun p q =>
    if p.2 = q.2 then
      (if ctrl p.2 then (if adj then Mᴴ else M) p.1 q.1 else (1 : Matrix Y Y ℂ) p.1 q.1)
    else 0

/-- One call of `M` placed on a register `W ≃ Y × Z` by a fixed bijection `e` of basis states. -/
def callOp {W Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z] (e : W ≃ Y × Z)
    (adj : Bool) (ctrl : Z → Bool) (M : Matrix Y Y ℂ) : Matrix W W ℂ :=
  (controlledCall adj ctrl M).submatrix e e

/-- A step of an oracle circuit on the register `W`. -/
inductive Step (ι : Type) (X : ι → Type) (W : Type) [Fintype W] [DecidableEq W] : Type
  /-- A free oracle-independent unitary gate. -/
  | gate (U : Matrix W W ℂ) (hU : U ∈ Matrix.unitaryGroup W ℂ)
  /-- One call of oracle `i` (adjoint if `adj`, controlled by `ctrl` on the spectator register
  `Fin n`), placed on `W` by the fixed bijection `e`. -/
  | call (i : ι) (adj : Bool) (n : ℕ) (e : W ≃ X i × Fin n) (ctrl : Fin n → Bool)

/-- An oracle circuit with system register `Sys`, ancilla register `Fin (nAnc + 1)` (zero state
`0`), and oracles `O i` on `X i`. -/
structure OracleCircuit (ι : Type) (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (Sys : Type) [Fintype Sys] [DecidableEq Sys] where
  /-- The ancilla register is `Fin (nAnc + 1)`. -/
  nAnc : ℕ
  /-- The steps, in the order they are applied. -/
  steps : List (Step ι X (Fin (nAnc + 1) × Sys))

namespace OracleCircuit

variable {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {Sys : Type} [Fintype Sys] [DecidableEq Sys]

/-- The matrix of one step for the oracle instance `O`. -/
def stepMatrix {W : Type} [Fintype W] [DecidableEq W] (O : ∀ i, Matrix (X i) (X i) ℂ) :
    Step ι X W → Matrix W W ℂ
  | .gate U _ => U
  | .call i adj _ e ctrl => callOp e adj ctrl (O i)

/-- The circuit instantiated at the oracles `O`: the product of its steps, first step rightmost. -/
def eval (C : OracleCircuit ι X Sys) (O : ∀ i, Matrix (X i) (X i) ℂ) :
    Matrix (Fin (C.nAnc + 1) × Sys) (Fin (C.nAnc + 1) × Sys) ℂ :=
  C.steps.foldl (fun acc s => stepMatrix O s * acc) 1

/-- Whether a step is an oracle call. -/
def Step.isCall {W : Type} [Fintype W] [DecidableEq W] : Step ι X W → Bool
  | .gate _ _ => false
  | .call _ _ _ _ _ => true

/-- Whether a step is a call of oracle `i`. -/
def Step.isCallTo [DecidableEq ι] {W : Type} [Fintype W] [DecidableEq W] (i : ι) :
    Step ι X W → Bool
  | .gate _ _ => false
  | .call j _ _ _ _ => decide (j = i)

/-- Total number of oracle calls (each call of an oracle, its adjoint or a controlled version
counts one). -/
def queryCount (C : OracleCircuit ι X Sys) : ℕ := C.steps.countP Step.isCall

/-- Number of calls of oracle `i`. -/
def callsTo [DecidableEq ι] (C : OracleCircuit ι X Sys) (i : ι) : ℕ :=
  C.steps.countP (Step.isCallTo i)

/-- The circuit, instantiated at `O`, is an `(α, ·, ϵ)`-block-encoding of `A` (ancillas start and
are post-selected in `0`). -/
def IsBlockEncodingAt (C : OracleCircuit ι X Sys) (O : ∀ i, Matrix (X i) (X i) ℂ) (α ϵ : ℝ)
    (A : Matrix Sys Sys ℂ) : Prop :=
  IsBlockEncoding α ϵ (C.eval O) 0 A

end OracleCircuit

/-- `circuitProd G O = G_L O_{L−1} G_{L−1} ⋯ G_1 O_0 G_0` for gates `G_0, …, G_L` and operators
`O_0, …, O_{L−1}`. -/
def circuitProd {H : Type} [Fintype H] [DecidableEq H] {L : ℕ} (G : Fin (L + 1) → Matrix H H ℂ)
    (O : Fin L → Matrix H H ℂ) : Matrix H H ℂ :=
  (List.ofFn fun k : Fin L => G k.succ * O k).foldl (fun acc M => M * acc) (G 0)

/-- `orderedProd V = V_{L−1} ⋯ V_1 V_0`. -/
def orderedProd {H : Type} [Fintype H] [DecidableEq H] {L : ℕ} (V : Fin L → Matrix H H ℂ) :
    Matrix H H ℂ :=
  (List.ofFn V).foldl (fun acc M => M * acc) 1

end TransducerLCU


