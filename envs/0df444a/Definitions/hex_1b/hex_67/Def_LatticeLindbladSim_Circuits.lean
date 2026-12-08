-- Prove2me | Definitions.hex_1b.hex_67.Def_LatticeLindbladSim_Circuits
-- name    : LatticeLindbladSim_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:13.1436+00:00
-- url     : https://prove2.me/theorems/1b67536c-4b2d-5c7a-8bb5-60dacd399685
-- title:
--   Gate and oracle circuits, block-encodings (Definition 3.20), the ranking of Definition E.3 and binary encodings
-- statement:
--   `QCirc R dims O Sig` is a circuit on a finite family of registers $R$ (register $r$ of dimension `dims r`): a list of operations `QOp`, each an arbitrary unitary on one register, an arbitrary unitary on two distinct registers (no locality constraint, the paper's continuous single- and two-qubit/qudit gates), or a call of oracle $o$ — a unitary on the index type `Sig o` — on named registers, optionally controlled by a qubit and optionally inverted. The circuit is syntax and does not depend on the oracle unitaries; `QCirc.unitary c orc` is its unitary given the oracles (first operation applied first), `gateCount` counts gates and `callCount` counts oracle calls. `GCirc` are circuits without oracles. `withAnc dims na` appends `na` ancilla qubits, `joinAnc0` sets them to $|0\rangle$, `blockOf U` $=\langle0|_aU|0\rangle_a$ and `IsBlockEncoding α ε U M` is Definition 3.20: $U$ unitary and $\|\alpha\langle0|_aU|0\rangle_a-M\|\le\varepsilon$. `vecNorm` is the Euclidean norm; `bitsOf w x` the $w$-bit little-endian register holding $x$. `rankE3` is the ranking of Definition E.3 ($r_i=i$, $r_{i_1\dots i_k}=r_{i_1\dots i_{k-1}}+\sum_{j=k}^{i_k-1}\binom{j-1}{k-1}$); `encNum`/`encList` is a self-delimiting binary encoding of lists of natural numbers (binary digits doubled, separator 01) used with Mathlib's `Turing.TM2ComputableInPolyTime`.
-- source:
--   arXiv:2609.36203v1, Definition 3.20, p. 22; Appendices D–F, pp. 42–51; Definition E.3, p. 46

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model

/-!
# Gate circuits, oracle circuits, block-encodings and lexicographic ranking

Definitions for arXiv:2609.36203v1, Definition 3.20 (p. 22), Appendices D–F (pp. 42–51) and
Definition E.3 (p. 46).

* `QCirc R dims O Sig` — a circuit on a finite set `R` of registers (register `r` has dimension
  `dims r`): a list of operations, each an arbitrary unitary on one register, an arbitrary
  unitary on two distinct registers ("continuous single and two-qubit (qudit) gates", no
  locality constraint), or a call to an oracle `o : O`. An oracle `o` is a unitary on the fixed
  index type `Sig o`; a call names the registers it acts on (`w`, with an identification `eqv` of
  their joint basis with `Sig o`), an optional control qubit and whether the inverse `U†` is
  called. The circuit is syntax: it does not depend on the oracle unitaries, which enter only in
  `QCirc.unitary orc`. `gateCount` counts gates, `callCount` counts oracle calls (each call to
  `U`, `U†` or controlled-`U` counts once).
* `blockOf U` — `⟨0|_a U |0⟩_a` for a circuit on `R ⊕ Fin na` (ancillas qubits);
  `IsBlockEncoding α ε U M` (Definition 3.20) — `‖α ⟨0|_a U |0⟩_a − M‖ ≤ ε` in operator norm.
* `vecNorm` — Euclidean norm of a vector; `bitsOf w x` — the little-endian `w`-bit register
  holding `x`.
* `rankE3` — the ranking of Definition E.3: `r_i = i`,
  `r_{i_1…i_k} = r_{i_1…i_{k−1}} + ∑_{j=k}^{i_k−1} C(j−1, k−1)`.
* `encNum`, `encList` — a self-delimiting binary encoding of lists of natural numbers (binary
  digits doubled, then the separator `01`), used with Mathlib's `Turing.TM2ComputableInPolyTime`.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- Joint basis of a family of registers. -/
abbrev RCfg {R : Type} (dims : R → ℕ) := (r : R) → Fin (dims r)

/-- One operation of a gate/oracle circuit. -/
inductive QOp (R : Type) (dims : R → ℕ) (O : Type) (Sig : O → Type) where
  /-- an arbitrary unitary on one register -/
  | g1 (r : R) (U : Op (Fin (dims r))) (hU : U ∈ Matrix.unitaryGroup (Fin (dims r)) ℂ)
  /-- an arbitrary unitary on two distinct registers -/
  | g2 (r₁ r₂ : R) (hne : r₁ ≠ r₂) (U : Op (Fin (dims r₁) × Fin (dims r₂)))
      (hU : U ∈ Matrix.unitaryGroup (Fin (dims r₁) × Fin (dims r₂)) ℂ)
  /-- a call of oracle `o` (or of its inverse if `adj`) on the registers `w`, optionally
  controlled on the qubit `ctrl` being `|1⟩` -/
  | call (o : O) (k : ℕ) (w : Fin k → R) (hw : Function.Injective w)
      (eqv : ((i : Fin k) → Fin (dims (w i))) ≃ Sig o) (ctrl : Option R)
      (hctrl : ∀ q ∈ ctrl, q ∉ Set.range w ∧ dims q = 2) (adj : Bool)

/-- A gate/oracle circuit: operations applied in list order. -/
abbrev QCirc (R : Type) (dims : R → ℕ) (O : Type) (Sig : O → Type) := List (QOp R dims O Sig)

section circ

variable {R : Type} [Fintype R] [DecidableEq R] {dims : R → ℕ} {O : Type} {Sig : O → Type}
  [∀ o, Fintype (Sig o)] [∀ o, DecidableEq (Sig o)]

/-- The matrix of one operation, given the oracle unitaries. -/
def QOp.mat (orc : (o : O) → Op (Sig o)) : QOp R dims O Sig → Op (RCfg dims)
  | .g1 r U _ => fun c c' => U (c r) (c' r) * if ∀ r', r' ≠ r → c r' = c' r' then 1 else 0
  | .g2 r₁ r₂ _ U _ => fun c c' => U (c r₁, c r₂) (c' r₁, c' r₂) *
      if ∀ r', r' ≠ r₁ → r' ≠ r₂ → c r' = c' r' then 1 else 0
  | .call o _ w _ eqv ctrl _ adj => fun c c' =>
      let act : ℂ := (if adj then (orc o)ᴴ else orc o) (eqv fun i => c (w i)) (eqv fun i => c' (w i)) *
        if ∀ r', r' ∉ Set.range w → c r' = c' r' then 1 else 0
      match ctrl with
      | none => act
      | some q => if (c q).val = 1 then act else if c = c' then 1 else 0

/-- The unitary of a circuit (first operation applied first). -/
def QCirc.unitary (c : QCirc R dims O Sig) (orc : (o : O) → Op (Sig o)) : Op (RCfg dims) :=
  ((c.map (QOp.mat orc)).reverse).prod

end circ

/-- Number of gates (oracle calls excluded). -/
def QCirc.gateCount {R : Type} {dims : R → ℕ} {O : Type} {Sig : O → Type}
    (c : QCirc R dims O Sig) : ℕ :=
  (c.filter fun g => match g with | .call .. => false | _ => true).length

/-- Number of oracle calls. -/
def QCirc.callCount {R : Type} {dims : R → ℕ} {O : Type} {Sig : O → Type}
    (c : QCirc R dims O Sig) : ℕ :=
  (c.filter fun g => match g with | .call .. => true | _ => false).length

/-- Circuits without oracles. -/
abbrev GCirc (R : Type) (dims : R → ℕ) := QCirc R dims Empty Empty.elim

/-- The unitary of a circuit without oracles. -/
def GCirc.unitary {R : Type} [Fintype R] [DecidableEq R] {dims : R → ℕ} (c : GCirc R dims) :
    Op (RCfg dims) :=
  QCirc.unitary (Sig := Empty.elim) c (fun o => o.elim)

/-- Dimensions of a register family extended by `na` ancilla qubits. -/
def withAnc {R : Type} (dims : R → ℕ) (na : ℕ) : R ⊕ Fin na → ℕ := Sum.elim dims fun _ => 2

/-- Configuration with all ancillas in `|0⟩`. -/
def joinAnc0 {R : Type} {dims : R → ℕ} {na : ℕ} (x : RCfg dims) : RCfg (withAnc dims na)
  | .inl r => x r
  | .inr _ => (0 : Fin 2)

/-- `⟨0|_a U |0⟩_a`. -/
def blockOf {R : Type} {dims : R → ℕ} {na : ℕ} (U : Op (RCfg (withAnc dims na))) :
    Op (RCfg dims) :=
  fun x y => U (joinAnc0 x) (joinAnc0 y)

/-- Definition 3.20: `U` is an `(α, ε)`-block-encoding of `M` with `na` ancilla qubits. -/
def IsBlockEncoding {R : Type} [Fintype R] [DecidableEq R] {dims : R → ℕ} {na : ℕ} (α ε : ℝ)
    (U : Op (RCfg (withAnc dims na))) (M : Op (RCfg dims)) : Prop :=
  U ∈ Matrix.unitaryGroup _ ℂ ∧ opNorm ((α : ℂ) • blockOf U - M) ≤ ε

/-- Euclidean norm of a vector. -/
def vecNorm {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

/-- The little-endian `w`-bit register holding `x`. -/
def bitsOf (w x : ℕ) : Fin w → Fin 2 := fun i => if x.testBit i.val then 1 else 0

/-! ## Definition E.3 and binary encodings -/

/-- Ranking on a reversed tuple (last entry first). -/
def rankRev : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x :: y :: rest =>
      rankRev (y :: rest) + ∑ j ∈ Finset.Ico (rest.length + 2) x, (j - 1).choose (rest.length + 1)

/-- Definition E.3: the rank `r_{i_1 … i_k}` of the tuple `[i_1, …, i_k]`. -/
def rankE3 (l : List ℕ) : ℕ := rankRev l.reverse

/-- Binary digits of `n` (Mathlib's `Computability.encodeNat`) with every digit doubled, then
the separator `01`. -/
def encNum (n : ℕ) : List Bool :=
  (Computability.encodeNat n).flatMap (fun b => [b, b]) ++ [false, true]

/-- Self-delimiting binary encoding of a list of natural numbers. -/
def encList (l : List ℕ) : List Bool := l.flatMap encNum

end LatticeLindbladSim


