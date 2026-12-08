-- Prove2me | Definitions.hex_39.hex_8c.Def_QROMSuccinctQMA_Oracle
-- name    : QROMSuccinctQMA_Oracle
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:09.044172+00:00
-- url     : https://prove2.me/theorems/398c9efc-7618-5905-a808-c64e93faff58
-- title:
--   Oracle-aided circuits, stateful oracle algorithms with a selection register, query mass (Definitions 2.1, 2.3) and no-collision variants
-- statement:
--   - A stateful oracle with interface basis I and state basis S is an operator on I × S (the query gate U_{XYS}).
--   - `OCirc α I`: an oracle-aided unitary circuit on registers α: operators U_0, …, U_k interleaved with k oracle queries, the j-th using the tensor factor `qreg j` of α (a lens) as query and answer registers; `eval V` is its operator with the oracle V; `inv` is the inverse circuit (reversed, adjoint unitaries, same oracle calls). `OCirc2` has two oracles. Unitarity of the U_j is the predicate `OCirc.IsUnitary`.
--   - `OracleAlg ι I R`: a quantum algorithm with superposition access to the oracles (V_i)_{i∈ι}: registers N (selection, basis ι), I (interface), R (rest); unitaries U_0, …, U_q not acting on any oracle state; each query is the gate Σ_i |i⟩⟨i|_N ⊗ (V_i)_{IS} (`queryGate`). Measurements are deferred, so this is every (computationally unbounded) quantum algorithm with q queries.
--   - A run is a list of `Step`s (operator, query flag). `massAlong (|i⟩⟨i|_N) L ψ` = Σ over the query steps of ‖|i⟩⟨i|_N |ψ_j⟩‖², |ψ_j⟩ the state just before the j-th query: TotalMass(A, i) (Definitions 2.1, 2.3).
--   - `checkAroundQueries P L` inserts the operator P before and after every query (a projective check kept on its accepting branch, e.g. Π_NoCol for A_NoCollision); `checkBeforeQueries P I c L` inserts it before the i-th query for i ∈ I, and at the end if the number after the last query is in I (the output step counts as query t + 1).
-- source:
--   Chiesa and Hu, Succinct Arguments for QMA in the Quantum Random Oracle Model, arXiv:2609.37429v2, Section 2.2, pp. 7-8; Lemma 2.5, p. 9

import Mathlib
import Definitions.hex_38.hex_b5.Def_QROMSuccinctQMA_CompressedOracle

set_option autoImplicit false

open scoped Kronecker Matrix

/-!
# Oracle circuits, stateful oracle algorithms and query mass (Section 2.2)

Chiesa and Hu, arXiv:2609.37429v2, Section 2.2 (p. 7): oracle-aided unitary circuits with
stateful oracles `U(S)`, several oracles queried in superposition through a selection register
`N`, query probability mass (Definition 2.1), total query mass (Definition 2.3); Lemma 2.5's
no-collision variants (p. 9).

Model.
* A *stateful oracle* with interface basis `I` and state basis `S` is an operator
  `V : Matrix (I × S) (I × S) ℂ` (the query gate `U_{XYS}`; for `U(S)` the interface is the
  query and answer registers `XY`).
* An algorithm with access to oracles `(V_i)_{i ∈ ι}` has registers with basis `ι × I × R`: the
  oracle-selection register `N` (basis `ι`), one interface register `I` on which every oracle
  acts (each oracle may use only part of it), and the rest `R`. It is a list of unitaries
  `U_0, …, U_q` on these registers, none acting on the oracle state; a query is the controlled
  gate `Σ_i |i⟩⟨i|_N ⊗ (V_i)_{I S}` (`queryGate`). Separate interface registers per oracle are no
  loss of generality (the algorithm may swap shared registers in and out, controlled on `N`).
  Measurements are deferred, so this is every quantum algorithm (computationally unbounded,
  with an arbitrary finite-dimensional workspace).
* `mass(A, i, j) = ‖|i⟩⟨i|_N |ψ_j⟩‖²`, `|ψ_j⟩` the joint state just before the `j`-th query;
  `TotalMass(A, i) = Σ_j mass(A, i, j)`.
* A run is recorded as a list of `Step`s (an operator, and whether it is an oracle query of the
  algorithm whose mass is counted), so that games interleaving an algorithm with other
  operations (projective checks, the game's own oracle calls) compute masses on the actual
  states of the game.
-/

namespace QROMSuccinctQMA

noncomputable section

/-! ### Lenses and oracle-aided circuits -/

/-- A lens: a tensor factor `β` of a register `α` (`α ≅ β ⊗ rest`), with `get` reading the
`β`-part of a basis state and `set` overwriting it. -/
structure Lens (α β : Type) where
  get : α → β
  set : α → β → α
  get_set : ∀ a b, get (set a b) = b
  set_get : ∀ a, set a (get a) = a
  set_set : ∀ a b b', set (set a b) b' = set a b'

variable {α β I S R ι : Type}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype I] [DecidableEq I]
variable [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- `V` applied on the factor `L` of `α` (and the oracle state `S`), identity elsewhere. -/
def lensLift (L : Lens α β) (V : Matrix (β × S) (β × S) ℂ) : Matrix (α × S) (α × S) ℂ :=
  Matrix.of fun p q => if L.set q.1 (L.get p.1) = p.1 then V (L.get p.1, p.2) (L.get q.1, q.2) else 0

/-- `V` applied through an explicit `get`/`set` pair (a tensor factor of `α` given by reading
and overwriting its basis labels), identity elsewhere: the same formula as `lensLift`, for
factors whose lens laws are evident from the definitions (e.g. disjoint array slots). -/
def rawLensLift (get : α → β) (set : α → β → α) (V : Matrix (β × S) (β × S) ℂ) :
    Matrix (α × S) (α × S) ℂ :=
  Matrix.of fun p q => if set q.1 (get p.1) = p.1 then V (get p.1, p.2) (get q.1, q.2) else 0

/-- An oracle-aided unitary circuit on registers `α` (Section 2.2): unitaries `U_0, …, U_k`
interleaved with `k` queries to a stateful oracle with interface `I`; the `j`-th query uses the
factor `qreg j` of `α` as its query and answer registers. (Unitarity of the `U_j` is the predicate
`OCirc.IsUnitary`, assumed where a statement needs it.) -/
structure OCirc (α I : Type) [Fintype α] [DecidableEq α] where
  k : ℕ
  U : Fin (k + 1) → Matrix α α ℂ
  qreg : Fin k → Lens α I

/-- The operator `U_k Q_k ⋯ U_1 Q_1 U_0` of an oracle-aided circuit run with the stateful oracle
`V` (state `S`); `Q_j` is `V` on `qreg j` and `S`. -/
def OCirc.eval (C : OCirc α I) (V : Matrix (I × S) (I × S) ℂ) : Matrix (α × S) (α × S) ℂ :=
  (List.ofFn fun j : Fin C.k => onFst (C.U j.succ) * lensLift (C.qreg j) V).foldl
    (fun acc G => G * acc) (onFst (C.U 0))

/-- The inverse circuit `C†` (p. 7: "the inverse of `C^f` can also be implemented with oracle
access to `f`"): the unitaries `U_j†` in reverse order, the same oracle queried at the same
places. With a self-inverse oracle (`U_f`, the compressed oracle `O`) its evaluation is
`(C.eval V)†`. -/
def OCirc.inv (C : OCirc α I) : OCirc α I where
  k := C.k
  U := fun j => (C.U (Fin.rev j))ᴴ
  qreg := fun j => C.qreg (Fin.rev j)

/-- The non-oracle gates of the circuit are unitary. -/
def OCirc.IsUnitary (C : OCirc α I) : Prop := ∀ j, QROMSuccinctQMA.IsUnitary (C.U j)

/-- The no-collision variant of `C.eval V` (Section 5.3, p. 24): the projective check `P` on the
oracle state (`P = Π_NoCol`) before and after every oracle call, kept on its accepting branch. -/
def OCirc.evalNC (C : OCirc α I) (V : Matrix (I × S) (I × S) ℂ) (P : Matrix S S ℂ) :
    Matrix (α × S) (α × S) ℂ :=
  (List.ofFn fun j : Fin C.k => onFst (C.U j.succ) * onSnd P * lensLift (C.qreg j) V * onSnd P).foldl
    (fun acc G => G * acc) (onFst (C.U 0))

/-- An oracle-aided circuit with access to two stateful oracles (sharing the state `S`), e.g.
`U_Sim` and `U_Ext`: query `j` goes to the first oracle through a lens to `I₁` or to the second
through a lens to `I₂`. -/
structure OCirc2 (α I₁ I₂ : Type) [Fintype α] [DecidableEq α] where
  k : ℕ
  U : Fin (k + 1) → Matrix α α ℂ
  qreg : Fin k → Lens α I₁ ⊕ Lens α I₂

/-- The operator of a two-oracle circuit run with the oracles `V₁`, `V₂`. -/
def OCirc2.eval {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (C : OCirc2 α I₁ I₂) (V₁ : Matrix (I₁ × S) (I₁ × S) ℂ) (V₂ : Matrix (I₂ × S) (I₂ × S) ℂ) :
    Matrix (α × S) (α × S) ℂ :=
  (List.ofFn fun j : Fin C.k =>
      onFst (C.U j.succ) *
        (match C.qreg j with
          | Sum.inl L => lensLift L V₁
          | Sum.inr L => lensLift L V₂)).foldl
    (fun acc G => G * acc) (onFst (C.U 0))

/-- The no-collision variant of a two-oracle circuit: `P` before and after every oracle call. -/
def OCirc2.evalNC {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (C : OCirc2 α I₁ I₂) (V₁ : Matrix (I₁ × S) (I₁ × S) ℂ) (V₂ : Matrix (I₂ × S) (I₂ × S) ℂ)
    (P : Matrix S S ℂ) : Matrix (α × S) (α × S) ℂ :=
  (List.ofFn fun j : Fin C.k =>
      onFst (C.U j.succ) * onSnd P *
        (match C.qreg j with
          | Sum.inl L => lensLift L V₁
          | Sum.inr L => lensLift L V₂) * onSnd P).foldl
    (fun acc G => G * acc) (onFst (C.U 0))

/-- The inverse of a two-oracle circuit (reversed, adjoint unitaries, same oracle calls). -/
def OCirc2.inv {I₁ I₂ : Type} (C : OCirc2 α I₁ I₂) : OCirc2 α I₁ I₂ where
  k := C.k
  U := fun j => (C.U (Fin.rev j))ᴴ
  qreg := fun j => C.qreg (Fin.rev j)

/-! ### Stateful oracle algorithms with a selection register -/

/-- The query gate `Σ_{i ∈ ι} |i⟩⟨i|_N ⊗ (V_i)_{I S}` on registers `(N, I, R)` and the oracle
state `S` (p. 7); `R` is untouched. -/
def queryGate (V : ι → Matrix (I × S) (I × S) ℂ) :
    Matrix ((ι × I × R) × S) ((ι × I × R) × S) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ p.1.2.2 = q.1.2.2 then V p.1.1 (p.1.2.1, p.2) (q.1.2.1, q.2) else 0

/-- Two oracles on a split interface `I₁ × I₂`: `false ↦ V₁` on `I₁`, `true ↦ V₂` on `I₂`. -/
def pairOracles {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (V₁ : Matrix (I₁ × S) (I₁ × S) ℂ) (V₂ : Matrix (I₂ × S) (I₂ × S) ℂ) :
    Bool → Matrix ((I₁ × I₂) × S) ((I₁ × I₂) × S) ℂ
  | false => Matrix.of fun p q => if p.1.2 = q.1.2 then V₁ (p.1.1, p.2) (q.1.1, q.2) else 0
  | true => Matrix.of fun p q => if p.1.1 = q.1.1 then V₂ (p.1.2, p.2) (q.1.2, q.2) else 0

/-- The projector `|i⟩⟨i|_N` on the selection register. -/
def selProj (i : ι) : Matrix (ι × I × R) (ι × I × R) ℂ :=
  Matrix.diagonal fun p => if p.1 = i then 1 else 0

/-- A quantum algorithm with superposition access to stateful oracles (Section 2.2): registers
`(N, I, R)` with bases `ι`, `I`, `R`; unitaries `U_0, …, U_q` (none acts on any oracle state),
the `j`-th query between `U_{j-1}` and `U_j`. `q` is its number of queries. -/
structure OracleAlg (ι I R : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] where
  q : ℕ
  U : Fin (q + 1) → Matrix (ι × I × R) (ι × I × R) ℂ
  unitary : ∀ j, IsUnitary (U j)

/-- A step of a game: an operator, and whether it is an oracle query of the algorithm whose
query mass is being counted. -/
structure Step (G : Type) where
  op : Matrix G G ℂ
  isQuery : Bool

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The state after running a list of steps (in chronological order) on `v`. -/
def runSteps : List (Step G) → (G → ℂ) → (G → ℂ)
  | [], v => v
  | s :: ss, v => runSteps ss (s.op *ᵥ v)

/-- `Σ_{query steps j} ‖P |ψ_j⟩‖²`, `|ψ_j⟩` the state just before the `j`-th query step: with
`P = |i⟩⟨i|_N` this is `TotalMass(A, i)` (Definitions 2.1 and 2.3). -/
def massAlong (P : Matrix G G ℂ) : List (Step G) → (G → ℂ) → ℝ
  | [], _ => 0
  | s :: ss, v => (if s.isQuery then vnorm (P *ᵥ v) ^ 2 else 0) + massAlong P ss (s.op *ᵥ v)

/-- The number of query steps. -/
def numQueries (L : List (Step G)) : ℕ := (L.filter fun s => s.isQuery).length

/-- Lift every step along an operator map (e.g. `A ↦ A ⊗ I`), keeping the query flags. -/
def Step.mapOp {G' : Type} (f : Matrix G G ℂ → Matrix G' G' ℂ) (s : Step G) : Step G' :=
  ⟨f s.op, s.isQuery⟩

/-- The steps of an algorithm `A` run with the oracles `V` (on the registers of `A` and the
oracle state): `U_0`, then for each query the query gate followed by the next unitary. -/
def OracleAlg.steps (A : OracleAlg ι I R) (V : ι → Matrix (I × S) (I × S) ℂ) :
    List (Step ((ι × I × R) × S)) :=
  ⟨onFst (A.U 0), false⟩ ::
    (List.ofFn fun j : Fin A.q => [⟨queryGate V, true⟩, ⟨onFst (A.U j.succ), false⟩]).flatten

/-- Insert the operator `P` before and after every query step (the projective check
`{Π_NoCol, I − Π_NoCol}` of a no-collision variant, kept on its "no collision" branch). -/
def checkAroundQueries (P : Matrix G G ℂ) : List (Step G) → List (Step G)
  | [] => []
  | s :: ss =>
      if s.isQuery then ⟨P, false⟩ :: s :: ⟨P, false⟩ :: checkAroundQueries P ss
      else s :: checkAroundQueries P ss

/-- Insert `P` before the `i`-th query step for every `i ∈ Is` (queries counted from `c + 1`),
and at the end if the query number after the last one is in `Is` (the output step counts as
query `t + 1`). -/
def checkBeforeQueries (P : Matrix G G ℂ) (Is : Finset ℕ) : ℕ → List (Step G) → List (Step G)
  | c, [] => if c + 1 ∈ Is then [⟨P, false⟩] else []
  | c, s :: ss =>
      if s.isQuery then
        (if c + 1 ∈ Is then [⟨P, false⟩] else []) ++ s :: checkBeforeQueries P Is (c + 1) ss
      else s :: checkBeforeQueries P Is c ss

end

end QROMSuccinctQMA


