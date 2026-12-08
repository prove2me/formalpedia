-- Prove2me | Definitions.hex_bb.hex_7a.Def_QRandSelfRed_Circuit
-- name    : QRandSelfRed_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:31.515168+00:00
-- url     : https://prove2.me/theorems/bb7ae3f8-d252-5014-bdb1-1dfbdb175e47
-- title:
--   Quantum oracle circuits with two query slots, their semantics, randomized algorithms and resource counts (Section 3.4, pp. 15-16)
-- statement:
--   The quantum oracle circuit model of Section 3.4 (pp. 15-16). A circuit on $W$ qubits is a list of gates: an *elementary gate* is an arbitrary unitary on at most two distinct qubits; a *query gate* applies the first oracle (the $U_M$ slot) on a labelled set of wires, or the second oracle (the $U_{\mathcal O}$ slot) or its adjoint. A circuit does not contain the oracles: they are supplied to its semantics `Circ.mat`, so a circuit fixed before the oracles uses them only through query gates. Measurements are deferred: a circuit is run on a computational basis state and measured at the end (`outProb` is the Born probability of an event of the outcome). A randomized algorithm (`RandCirc`) is a finite family of circuits indexed by a uniformly random classical seed. Costs: `nElem` elementary gates, `nM` uses of $U_M$, `nO` uses of $U_{\mathcal O}$ or $U_{\mathcal O}^\dagger$, `nAdj` uses of the adjoint, and the running time `time T` $=$ `nElem + nM + T·nO` when one use of the second oracle costs $T$ and one $U_M$ query costs one. `embedCode e V` lets an operator $V$ on a finite set of classical values act on bit strings through an injective encoding $e$ (identity on strings that encode nothing); `permMat f` is the permutation matrix of $f$.
--
--   **Formalization Note** Classical control on intermediate measurements is simulated by controlled gates on the measured qubits (deferred measurement) at a constant-factor gate overhead, and classical randomness by the seed; this is the paper's hybrid model up to constant factors.
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Section 3.4, p. 15

import Definitions.hex_67.hex_34.Def_QRandSelfRed_Basics

/-!
# Quantum oracle circuits and their costs (Section 3.4, pp. 15-16)

arXiv:2609.39823v1, Section 3.4 "Quantum computing", pp. 15-16: "We work in the standard
uniform quantum oracle circuit model. The only input oracles are `U_M` and `U_𝒪`." A query to
`U_M` costs a constant number of elementary operations, a query to `U_𝒪` costs `T ≥ n`.

Model.
* A circuit acts on `W` qubits; computational basis states are `Fin W → Bool`.
* An *elementary gate* is an arbitrary unitary on at most two qubits (an ordered tuple of
  distinct wires). Every gate of a standard finite universal set, every classically
  controlled gate after deferring measurements, and every reversible classical gate on two
  bits is one (Toffoli and other `O(1)`-bit gates cost `O(1)` of them).
* Two *query slots*: `qM w` applies the matrix-entry oracle on the wires `w : ι₀ ↪ Fin W`;
  `qO adj w` applies the second oracle (`adj = true`: its adjoint) on `w : ι₁ ↪ Fin W`. The
  circuit is a syntactic object: it does not contain the oracles, which are supplied only to
  the semantics `Circ.mat`. Hence a circuit (or a family of circuits) quantified before the
  oracles uses them only through the query gates.
* Measurements are deferred: a circuit is run on a basis state and its output register is
  measured in the computational basis at the end (`outProb`). Intermediate measurements with
  classical control are simulated by controlled gates on the measured qubits (deferred
  measurement), at the same gate count up to a constant.
* A *randomized* algorithm (`RandCirc`) is a finite family of circuits indexed by a classical
  seed `σ ∈ Fin (S+1)`, run on a uniformly random seed.
* Costs: `nElem` elementary gates, `nM` uses of the first slot, `nO` uses of the second slot
  (the oracle or its adjoint), `nAdj` uses of the adjoint; the running time with cost `T` per
  use of the second slot is `time T = nElem + nM + T · nO`.
-/

namespace QRandSelfRed

open Matrix

/-- A gate occurrence of a circuit on `W` qubits with two oracle slots acting on wire-label
types `ι₀` (the `U_M` slot) and `ι₁` (the `U_𝒪` slot). -/
inductive Gate (W : ℕ) (ι₀ ι₁ : Type) where
  /-- An arbitrary unitary on `m ≤ 2` distinct wires. -/
  | elem (m : ℕ) (hm : m ≤ 2) (w : Fin m ↪ Fin W) (U : Matrix.unitaryGroup (Fin m → Bool) ℂ)
  /-- One use of the first oracle (`U_M`) on the wires `w`. -/
  | qM (w : ι₀ ↪ Fin W)
  /-- One use of the second oracle (`U_𝒪`), or of its adjoint when `adj = true`. -/
  | qO (adj : Bool) (w : ι₁ ↪ Fin W)

/-- A circuit is the list of its gates, applied in list order. -/
abbrev Circ (W : ℕ) (ι₀ ι₁ : Type) := List (Gate W ι₀ ι₁)

open Classical in
/-- The matrix of an operator `U` on the wires `w`, tensored with the identity on the other
wires of the `W`-qubit register. -/
noncomputable def embedGate {W : ℕ} {ι : Type} (w : ι ↪ Fin W)
    (U : Matrix (ι → Bool) (ι → Bool) ℂ) : Matrix (Fin W → Bool) (Fin W → Bool) ℂ :=
  fun s' s => if (∀ x : Fin W, x ∉ Set.range w → s' x = s x) then U (s' ∘ w) (s ∘ w) else 0

/-- The matrix of one gate, given the two oracles. -/
noncomputable def Gate.mat {W : ℕ} {ι₀ ι₁ : Type}
    (UM : Matrix (ι₀ → Bool) (ι₀ → Bool) ℂ) (UO : Matrix (ι₁ → Bool) (ι₁ → Bool) ℂ) :
    Gate W ι₀ ι₁ → Matrix (Fin W → Bool) (Fin W → Bool) ℂ
  | .elem _ _ w U => embedGate w (U : Matrix (Fin _ → Bool) (Fin _ → Bool) ℂ)
  | .qM w => embedGate w UM
  | .qO false w => embedGate w UO
  | .qO true w => embedGate w UOᴴ

/-- The matrix of a circuit: the first gate of the list is applied first. -/
noncomputable def Circ.mat {W : ℕ} {ι₀ ι₁ : Type}
    (UM : Matrix (ι₀ → Bool) (ι₀ → Bool) ℂ) (UO : Matrix (ι₁ → Bool) (ι₁ → Bool) ℂ) :
    Circ W ι₀ ι₁ → Matrix (Fin W → Bool) (Fin W → Bool) ℂ
  | [] => 1
  | g :: C => Circ.mat UM UO C * g.mat UM UO

/-- The all-zero basis string. -/
def zeroStr (W : ℕ) : Fin W → Bool := fun _ => false

open Classical in
/-- The basis string holding `bits` on the input wires `inp` and `0` on every other wire. -/
noncomputable def loadStr {W : ℕ} {κ : Type} (inp : κ ↪ Fin W) (bits : κ → Bool) :
    Fin W → Bool :=
  fun x => if h : ∃ i, inp i = x then bits h.choose else false

/-- The final state of a circuit run on the basis state `s₀`. -/
noncomputable def Circ.run {W : ℕ} {ι₀ ι₁ : Type}
    (UM : Matrix (ι₀ → Bool) (ι₀ → Bool) ℂ) (UO : Matrix (ι₁ → Bool) (ι₁ → Bool) ℂ)
    (C : Circ W ι₀ ι₁) (s₀ : Fin W → Bool) : (Fin W → Bool) → ℂ :=
  (Circ.mat UM UO C) *ᵥ (Pi.single s₀ 1)

open Classical in
/-- Probability that a computational-basis measurement of the state `ψ` (of all wires) gives
an outcome in the event `E`: `Σ_{s ∈ E} |ψ(s)|²`. -/
noncomputable def outProb {W : ℕ} (ψ : (Fin W → Bool) → ℂ) (E : (Fin W → Bool) → Prop) : ℝ :=
  ∑ s, if E s then ‖ψ s‖ ^ 2 else 0

/-- Indicator of an elementary gate. -/
def Gate.isElem {W : ℕ} {ι₀ ι₁ : Type} : Gate W ι₀ ι₁ → Bool
  | .elem .. => true
  | _ => false

/-- Indicator of a use of the first oracle. -/
def Gate.isM {W : ℕ} {ι₀ ι₁ : Type} : Gate W ι₀ ι₁ → Bool
  | .qM _ => true
  | _ => false

/-- Indicator of a use of the second oracle or of its adjoint. -/
def Gate.isO {W : ℕ} {ι₀ ι₁ : Type} : Gate W ι₀ ι₁ → Bool
  | .qO _ _ => true
  | _ => false

/-- Indicator of a use of the adjoint of the second oracle. -/
def Gate.isAdj {W : ℕ} {ι₀ ι₁ : Type} : Gate W ι₀ ι₁ → Bool
  | .qO true _ => true
  | _ => false

/-- Number of elementary gates. -/
def Circ.nElem {W : ℕ} {ι₀ ι₁ : Type} (C : Circ W ι₀ ι₁) : ℕ := C.countP Gate.isElem

/-- Number of uses of the first oracle (`U_M`). -/
def Circ.nM {W : ℕ} {ι₀ ι₁ : Type} (C : Circ W ι₀ ι₁) : ℕ := C.countP Gate.isM

/-- Number of uses of the second oracle (`U_𝒪`) or of its adjoint. -/
def Circ.nO {W : ℕ} {ι₀ ι₁ : Type} (C : Circ W ι₀ ι₁) : ℕ := C.countP Gate.isO

/-- Number of uses of the adjoint of the second oracle. -/
def Circ.nAdj {W : ℕ} {ι₀ ι₁ : Type} (C : Circ W ι₀ ι₁) : ℕ := C.countP Gate.isAdj

/-- Running time when one use of the second oracle (or its adjoint) costs `T` elementary
operations and one use of `U_M` costs one: `nElem + nM + T · nO`. -/
def Circ.time {W : ℕ} {ι₀ ι₁ : Type} (T : ℕ) (C : Circ W ι₀ ι₁) : ℕ :=
  C.nElem + C.nM + T * C.nO

/-- A randomized quantum oracle algorithm: a family of circuits indexed by a classical seed
`σ ∈ Fin (S+1)`, the seed being uniformly random. -/
structure RandCirc (W : ℕ) (ι₀ ι₁ : Type) where
  /-- `S + 1` is the number of seeds. -/
  S : ℕ
  /-- The circuit run on seed `σ`. -/
  circ : Fin (S + 1) → Circ W ι₀ ι₁

/-- Probability, over the uniform seed and the final measurement, that the outcome lies in
`E` when every circuit is run on the basis state `s₀`. -/
noncomputable def RandCirc.prob {W : ℕ} {ι₀ ι₁ : Type} (A : RandCirc W ι₀ ι₁)
    (UM : Matrix (ι₀ → Bool) (ι₀ → Bool) ℂ) (UO : Matrix (ι₁ → Bool) (ι₁ → Bool) ℂ)
    (s₀ : Fin W → Bool) (E : (Fin W → Bool) → Prop) : ℝ :=
  (∑ σ, outProb (Circ.run UM UO (A.circ σ) s₀) E) / ((A.S : ℝ) + 1)

open Classical in
/-- Decoding a bit string through an encoding `e` (the preimage when there is one). -/
noncomputable def decode {α ι : Type} (e : α → (ι → Bool)) (s : ι → Bool) : Option α :=
  if h : ∃ a, e a = s then some h.choose else none

open Classical in
/-- An operator `V` on a finite set `α` of classical values, acting on bit strings through the
injective encoding `e`: it acts as `V` on code words and as the identity on the strings that
encode nothing. -/
noncomputable def embedCode {α ι : Type} (e : α → (ι → Bool)) (V : Matrix α α ℂ) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  fun s' s =>
    match decode e s', decode e s with
    | some a', some a => V a' a
    | none, none => if s' = s then 1 else 0
    | _, _ => 0

open Classical in
/-- The permutation matrix `|f(a)⟩⟨a|` of a map `f` (a bijection in every use). -/
noncomputable def permMat {α : Type} (f : α → α) : Matrix α α ℂ :=
  fun a' a => if a' = f a then 1 else 0

end QRandSelfRed


