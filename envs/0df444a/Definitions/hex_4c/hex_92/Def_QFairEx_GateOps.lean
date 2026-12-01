-- Prove2me | Definitions.hex_4c.hex_92.Def_QFairEx_GateOps
-- name    : QFairEx_GateOps
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T19:11:32.207776+00:00
-- url     : https://prove2.me/theorems/4c920a46-2cfa-5dc3-b531-c1db578f396c
-- title:
--   Paulis modulo phase, Hadamard, CNOT and the physical gates of the protocol on registers of qubits
-- statement:
--   Notation for registers of qubits used in the fair-exchange construction. A register is indexed by a finite set $\iota$ of wires; its computational basis is $\{0,1\}^{\iota}$.
--
--   - **Paulis modulo global phase** (`Pad ι`). "Paulis are taken modulo global phase, so an $a$-qubit Pauli is $Q=X^xZ^z$ with $x,z\in\{0,1\}^a$." A Pauli is a function $k\mapsto(x_k,z_k)$ standing for $\bigotimes_k X^{x_k}Z^{z_k}$. `Pad.mul` is the product modulo phase (bitwise xor of the labels), `Pad.one` the identity, and `pauliOp P` the operator $|v\rangle\mapsto(-1)^{z\cdot v}\,|v\oplus x\rangle$.
--   - **Gates.** `hadOp S` is the Hadamard gate on every wire of a set $S$ (identity elsewhere); `cnotOp c t` is $\mathrm{CNOT}_{c\to t}$; `basisProj s` is $|s\rangle\langle s|$; `wireProj a y` projects onto the basis strings whose value on wire $a$ is $y$.
--   - **Physical gates of the protocol** (`PGate ι`): the identity, a single-qubit Pauli $X^xZ^z$ on one wire, a Hadamard on one wire, or $\mathrm{CNOT}_{c\to t}$. These are the gates that occur as one physical coordinate $U=G_i$ of a transversal logical gate $G\in\{I,X,Z,H,\mathrm{CNOT}\}$ (Protocol 6.7, step 1(c), treats exactly the cases "$U$ is a Pauli or a CNOT" and "$U=H_j$"). For such a gate, `op` is its operator; `conj` is the action $Q\mapsto UQU^\dagger$ on Paulis modulo phase (the identity when $U$ is a Pauli; $H$ exchanges $x$ and $z$ on its wire; $\mathrm{CNOT}_{c\to t}$ sends $X_c\mapsto X_cX_t$ and $Z_t\mapsto Z_cZ_t$); `pauliPart` is the gate itself when it is a Pauli and the identity otherwise; `map` renames wires.
--   - **Registers of slots.** `gateAt m off U` applies a gate given on wire positions $0,1,\dots$ to the positions $\mathrm{off},\mathrm{off}+1,\dots$ of an $m$-qubit register (a gate naming a position outside the register acts as the identity). `padOfList m R` reads a Pauli from a list of labels in slot order. `sandwich K X` is $KXK^\dagger$.
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), §6.1 p.33 ("Registers and keys"), Definition 3.16 item 1 (p.17), Protocol 6.7 step 1(c) (p.38)

import Mathlib
import Definitions.hex_36.hex_d7.Def_InvariantMoneySecurity_Decomposition_QuantumModel

set_option autoImplicit false

noncomputable section

namespace QFairEx

open InvariantMoneySecurity.Decomposition (Bits)

/-!
# Paulis, Hadamard and CNOT on registers of qubits

Chung, Lee, Raizes, Thyagarajan, *Quantum Fair Exchange*, STOC 2027 submission (manuscript of
2026-11-02, sha256 0099b883…), §3 (notation) and §6.1 (p.33, "Registers and keys": "Paulis are
taken modulo global phase, so an a-qubit Pauli is `Q = X^x Z^z` with `x, z ∈ {0,1}^a`").

A register of qubits is indexed by a finite type `ι` of wires; its computational basis is
`ι → Bool`. A Pauli modulo global phase is a function `ι → Bool × Bool`, wire `k ↦ (x_k, z_k)`.
-/

/-- A Pauli on the wires `ι` modulo global phase: `k ↦ (x_k, z_k)` stands for `⊗_k X^{x_k} Z^{z_k}`. -/
abbrev Pad (ι : Type) : Type := ι → Bool × Bool

/-- The identity Pauli. -/
def Pad.one {ι : Type} : Pad ι := fun _ => (false, false)

/-- The product of two Paulis modulo global phase. -/
def Pad.mul {ι : Type} (P Q : Pad ι) : Pad ι := fun k => (xor (P k).1 (Q k).1, xor (P k).2 (Q k).2)

/-- The operator `⊗_k X^{x_k} Z^{z_k}`: `|v⟩ ↦ (−1)^{z·v} |v ⊕ x⟩`. -/
def pauliOp {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pad ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  fun u v => if u = (fun k => xor (v k) (P k).1)
    then (-1 : ℂ) ^ (Finset.univ.filter (fun k => (P k).2 = true ∧ v k = true)).card else 0

/-- The Hadamard gate on every wire satisfying `S` (the identity on the others): the entry at
`(u, v)` is `∏_{k ∈ S} (−1)^{u_k v_k} / √2` when `u` and `v` agree outside `S`. -/
def hadOp {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Prop) [DecidablePred S] :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  fun u v => if (∀ k, ¬ S k → u k = v k)
    then ∏ k ∈ Finset.univ.filter S,
      ((if u k = true ∧ v k = true then (-1 : ℂ) else 1) / (Real.sqrt 2 : ℂ))
    else 0

/-- The action of `CNOT` with control `c` and target `t` on basis strings (the identity when
`c = t`). -/
def cnotFn {ι : Type} [DecidableEq ι] (c t : ι) (v : ι → Bool) : ι → Bool :=
  fun k => if k = t ∧ c ≠ t then xor (v k) (v c) else v k

/-- The gate `CNOT_{c→t}`. -/
def cnotOp {ι : Type} [Fintype ι] [DecidableEq ι] (c t : ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  fun u v => if u = cnotFn c t v then 1 else 0

/-- The projector onto the computational-basis string `s`. -/
def basisProj {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → Bool) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  fun u v => if u = s ∧ v = s then 1 else 0

/-- The projector onto the strings whose value on wire `a` is `y` (a computational-basis
measurement of wire `a` with outcome `y`). -/
def wireProj {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (y : Bool) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  fun u v => if u = v ∧ v a = y then 1 else 0

/-- **A physical gate of the protocol on wires `ι`**: the gates that can occur as one physical
coordinate `U = G_i` of a transversal logical gate `G ∈ {I, X, Z, H, CNOT}` (Definition 3.16,
item 1, and Protocol 6.7, step 1(c): "If `U` is a Pauli or a CNOT … If `U = H_j`"): the identity,
a single-qubit Pauli `X^x Z^z` on wire `a`, a Hadamard on wire `a`, or `CNOT_{c→t}`. -/
inductive PGate (ι : Type) : Type
  | id : PGate ι
  | pauli (a : ι) (x z : Bool) : PGate ι
  | had (a : ι) : PGate ι
  | cnot (c t : ι) : PGate ι

namespace PGate

variable {ι : Type}

/-- Renaming the wires. -/
def map {κ : Type} (f : ι → κ) : PGate ι → PGate κ
  | id => id
  | pauli a x z => pauli (f a) x z
  | had a => had (f a)
  | cnot c t => cnot (f c) (f t)

/-- The Pauli part of the gate: the gate itself if it is a Pauli, the identity otherwise. -/
def pauliPart [DecidableEq ι] : PGate ι → Pad ι
  | pauli a x z => fun k => if k = a then (x, z) else (false, false)
  | _ => Pad.one

/-- Conjugation of a Pauli by the gate, `Q ↦ U Q U†` modulo global phase: the identity for a
Pauli `U`; `H` exchanges `x` and `z` on its wire; `CNOT_{c→t}` maps `X_c ↦ X_c X_t` and
`Z_t ↦ Z_c Z_t`. (For these gates `U† Q U = U Q U†` modulo global phase.) -/
def conj [DecidableEq ι] : PGate ι → Pad ι → Pad ι
  | id, Q => Q
  | pauli _ _ _, Q => Q
  | had a, Q => fun k => if k = a then ((Q k).2, (Q k).1) else Q k
  | cnot c t, Q => fun k =>
      if c = t then Q k
      else if k = t then (xor (Q t).1 (Q c).1, (Q t).2)
      else if k = c then ((Q c).1, xor (Q c).2 (Q t).2)
      else Q k

/-- The operator of the gate. -/
def op [Fintype ι] [DecidableEq ι] : PGate ι → Matrix (ι → Bool) (ι → Bool) ℂ
  | id => 1
  | pauli a x z => pauliOp (fun k => if k = a then (x, z) else (false, false))
  | had a => hadOp (fun k => k = a)
  | cnot c t => cnotOp c t

end PGate

/-- The gate `U`, given on wire positions `0, 1, 2, …`, applied to the positions
`off, off + 1, …` of an `m`-qubit register. A gate that names a position outside the register
acts as the identity. -/
def gateAt (m off : ℕ) : PGate ℕ → Matrix (Bits m) (Bits m) ℂ
  | PGate.id => 1
  | PGate.pauli a x z => pauliOp (fun k : Fin m => if k.val = off + a then (x, z) else (false, false))
  | PGate.had a => hadOp (fun k : Fin m => k.val = off + a)
  | PGate.cnot c t =>
      if h : off + c < m ∧ off + t < m then cnotOp (⟨off + c, h.1⟩ : Fin m) ⟨off + t, h.2⟩ else 1

/-- The Pauli on an `m`-qubit register given by a list of labels in slot order (slots beyond the
list carry the identity). -/
def padOfList (m : ℕ) (R : List (Bool × Bool)) : Pad (Fin m) :=
  fun k => R.getD k.val (false, false)

/-- The map `X ↦ K X K†`. -/
def sandwich {α β : Type} [Fintype α] (K : Matrix β α ℂ) (X : Matrix α α ℂ) : Matrix β β ℂ :=
  K * X * K.conjTranspose

end QFairEx


