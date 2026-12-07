-- Prove2me | Definitions.hex_f8.hex_20.Def_QTimeLock_Circuit
-- name    : QTimeLock_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:08.527876+00:00
-- url     : https://prove2.me/theorems/f820932f-dfdb-5adc-a8a2-8997142fc052
-- title:
--   Oracle circuits, their running time and query rounds (cost model of Lemma 3.2)
-- statement:
--   The cost model of Definition 2.4 as fixed in the proof of Lemma 3.2: "We count each one- or two-qubit gate and each oracle call as one operation."
--
--   An **oracle circuit** on a set of wires is a sequence of operations: an arbitrary one-qubit unitary, an arbitrary two-qubit unitary on two distinct wires, or a query round (parallel oracle calls on disjoint wires, as in Section 2.1). Its **running time** is
--   $$\#\{\text{gates}\}+\#\{\text{oracle calls}\},$$
--   and its number of **query rounds** is the number of query layers. A circuit is run on an input state on its main wires with all ancilla wires in $|0\rangle$; its output is read by measuring designated wires, or by tracing out the ancillas.
--
--   These notions let Lemma 3.2 state running-time bounds for exact circuit implementations of PGen and PSolve.
--
--   **Formalization Note** Measurements are deferred to the end of the circuit; the gate set consists of exact one- and two-qubit unitaries, as counted in the proof of Lemma 3.2.
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 9, Definition 2.4; p. 12, proof of Lemma 3.2

import Mathlib
import Definitions.hex_9b.hex_ed.Def_QTimeLock_QROM

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace QTimeLock

/-! # Oracle circuits and their cost (Definition 2.4, p. 9; proof of Lemma 3.2, p. 12)

The cost model of the proof of Lemma 3.2: "We count each one- or two-qubit gate and each oracle
call as one operation, allowing single-qubit rotations with efficiently computable angles." A
circuit on the wires `W` is a list of operations: an arbitrary one-qubit unitary, an arbitrary
two-qubit unitary on two distinct wires, or a query round (a layer of parallel oracle calls on
disjoint wires, `Def_QTimeLock_QROM`). Its **time** is the number of gates plus the number of
oracle calls; its **query rounds** are its query layers. Measurements are deferred to the end. -/

/-- One operation of an oracle circuit on the wires `W`. -/
inductive Op (S : OracleSpec) (W : Type) where
  /-- a one-qubit gate `u` on wire `w` -/
  | gate1 (w : W) (u : Matrix (ZMod 2) (ZMod 2) ℂ)
  /-- a two-qubit gate `u` on wires `(w₁, w₂)` -/
  | gate2 (w₁ w₂ : W) (u : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ)
  /-- a query round: parallel oracle calls -/
  | query (L : List (Call S W))

/-- An oracle circuit: operations applied left to right. -/
abbrev Circuit (S : OracleSpec) (W : Type) := List (Op S W)

namespace Op

variable {S : OracleSpec} {W : Type}

/-- Well-formedness: gates are unitary, a two-qubit gate acts on two distinct wires, a query round
uses each wire at most once. -/
def WF [DecidableEq W] : Op S W → Prop
  | gate1 _ u => IsUnitary u
  | gate2 w₁ w₂ u => w₁ ≠ w₂ ∧ IsUnitary u
  | query L => LayerWF L

/-- Time of an operation: `1` per gate, `1` per oracle call. -/
def cost : Op S W → ℕ
  | gate1 _ _ => 1
  | gate2 _ _ _ => 1
  | query L => L.length

/-- `1` for a query round, `0` for a gate. -/
def isQuery : Op S W → ℕ
  | gate1 _ _ => 0
  | gate2 _ _ _ => 0
  | query _ => 1

/-- The matrix of an operation on `{0,1}^W` with oracle `H`. A one-qubit gate on `w` has entry
`⟨y|u|x⟩ = u(y_w, x_w)` when `y` and `x` agree off `w` and `0` otherwise; similarly for two-qubit
gates. -/
def mat [Fintype W] [DecidableEq W] (H : OracleFn S) : Op S W → Matrix (Qb W) (Qb W) ℂ
  | gate1 w u => Matrix.of fun y x =>
      if Function.update x w (y w) = y then u (y w) (x w) else 0
  | gate2 w₁ w₂ u => Matrix.of fun y x =>
      if Function.update (Function.update x w₁ (y w₁)) w₂ (y w₂) = y then
        u (y w₁, y w₂) (x w₁, x w₂) else 0
  | query L => layerMat H L

end Op

namespace Circuit

variable {S : OracleSpec} {W : Type}

/-- Every operation is well formed. -/
def WF [DecidableEq W] (C : Circuit S W) : Prop := ∀ op ∈ C, op.WF

/-- Running time: number of gates plus number of oracle calls. -/
def cost (C : Circuit S W) : ℕ := (C.map Op.cost).sum

/-- Number of query rounds. -/
def rounds (C : Circuit S W) : ℕ := (C.map Op.isQuery).sum

/-- The unitary of the whole circuit (first operation applied first). -/
def mat [Fintype W] [DecidableEq W] (H : OracleFn S) (C : Circuit S W) :
    Matrix (Qb W) (Qb W) ℂ :=
  C.foldl (fun acc op => op.mat H * acc) 1

end Circuit

/-- Join an assignment of the main wires `I` and of the ancilla wires `Fin a` into one assignment of
`I ⊕ Fin a`. -/
def joinQb {I : Type} {a : ℕ} (ζ : Qb I) (η : Qb (Fin a)) : Qb (I ⊕ Fin a) := Sum.elim ζ η

/-- The state `ρ ⊗ |0^a⟩⟨0^a|` on `I ⊕ Fin a`: the input `ρ` on the main wires, ancillas in `|0⟩`. -/
def withAncillas {I : Type} [Fintype I] [DecidableEq I] (a : ℕ) (ρ : Matrix (Qb I) (Qb I) ℂ) :
    Matrix (Qb (I ⊕ Fin a)) (Qb (I ⊕ Fin a)) ℂ :=
  Matrix.of fun y x =>
    if (fun j => y (Sum.inr j)) = 0 ∧ (fun j => x (Sum.inr j)) = 0 then
      ρ (fun i => y (Sum.inl i)) (fun i => x (Sum.inl i)) else 0

/-- The partial trace over the ancilla wires `Fin a` of an operator on `I ⊕ Fin a`. -/
def traceAncillas {I : Type} [Fintype I] {a : ℕ}
    (σ : Matrix (Qb (I ⊕ Fin a)) (Qb (I ⊕ Fin a)) ℂ) : Matrix (Qb I) (Qb I) ℂ :=
  Matrix.of fun ζ ζ' => ∑ η : Qb (Fin a), σ (joinQb ζ η) (joinQb ζ' η)

/-- The state produced by the circuit `C` on `I ⊕ Fin a` from the input `ρ` on `I` (ancillas `|0⟩`),
with oracle `H`. -/
def circOut {S : OracleSpec} {I : Type} [Fintype I] [DecidableEq I] {a : ℕ} (H : OracleFn S)
    (C : Circuit S (I ⊕ Fin a)) (ρ : Matrix (Qb I) (Qb I) ℂ) :
    Matrix (Qb (I ⊕ Fin a)) (Qb (I ⊕ Fin a)) ℂ :=
  C.mat H * withAncillas a ρ * (C.mat H)ᴴ

end QTimeLock


