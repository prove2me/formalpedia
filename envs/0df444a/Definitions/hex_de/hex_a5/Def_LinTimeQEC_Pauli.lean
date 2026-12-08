-- Prove2me | Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
-- name    : LinTimeQEC_Pauli
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:59.223799+00:00
-- url     : https://prove2.me/theorems/dea565bf-b8d6-5184-944b-f7b5400bb282
-- title:
--   Pauli frames, Hamming weight and CNOT circuits (layers, gate count, depth)
-- statement:
--   A Pauli operator on $N$ qubits up to phase is $X^xZ^z$ with $x,z\in\mathbb F_2^N$; its **weight** is the number of qubits $i$ with $(x_i,z_i)\ne(0,0)$. The **Hamming weight** $|v|$ of $v\in\mathbb F_2^\iota$ is its number of nonzero coordinates.
--
--   A **CNOT** $\mathrm{CNOT}_{ab}$ has control $a$ and target $b$; it acts on Pauli operators by conjugation as in Eqs. (21)-(22): $X_a\mapsto X_aX_b$, $Z_b\mapsto Z_aZ_b$, i.e. $x_b\mathrel{+}=x_a$ and $z_a\mathrel{+}=z_b$. A **layer** is a list of CNOTs; it is well formed when every gate has $a\ne b$ and the gates act on pairwise disjoint qubits. A **CNOT circuit** is a list of layers applied first to last; its **gate count** is the number of CNOTs and its **depth** the number of nonempty layers. Circuits can be relabelled along a qubit map.
--
--   **Formalization Note** The symplectic (Pauli-frame) action is the exact action of CNOT circuits on Pauli operators; it is used both to propagate stabilisers through an encoder and errors through an unencoder (CNOT is self-inverse).
-- source:
--   arXiv:2603.04543v2, Section 3, pp. 12-13, Eqs. (15)-(22); Section 5.1.1, pp. 21-22

import Mathlib

set_option autoImplicit false

/-!
Pauli frames, Hamming weight and CNOT circuits (layers, gate count, depth) for
Wills, Lin, Zhang, Hsieh, *Linear-Time Encodable and Decodable Quantum Error-Correcting Codes*,
arXiv:2603.04543v2, Section 3, pp. 12–13 (Eqs. (15)–(22)) and Section 5.1.1, pp. 21–22.
-/

namespace LinTimeQEC

/-- Hamming weight `|v|` of a binary vector: the number of nonzero coordinates (p. 12). -/
def wt {ι : Type} [Fintype ι] (v : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- A Pauli operator on `N` qubits up to phase, as its binary support vectors: `X^x Z^z`
(Eq. (15) and p. 14: "one may think of both of `Xx` and `Zx` as bit strings"). -/
structure Pauli (N : ℕ) where
  /-- The X-support. -/
  x : Fin N → ZMod 2
  /-- The Z-support. -/
  z : Fin N → ZMod 2

/-- The weight of a Pauli operator: the number of qubits on which it is not the identity. -/
def Pauli.weight {N : ℕ} (e : Pauli N) : ℕ :=
  (Finset.univ.filter fun i => e.x i ≠ 0 ∨ e.z i ≠ 0).card

/-- A CNOT gate `CNOT_{ab}` with control `a = ctrl` and target `b = tgt` (Eq. (20)).
That the two qubits differ is part of `Circuit.WF`. -/
structure CNOT (N : ℕ) where
  /-- The control qubit. -/
  ctrl : Fin N
  /-- The target qubit. -/
  tgt : Fin N

/-- Conjugation of a Pauli frame by a CNOT (Eqs. (21)–(22)): `X_a ↦ X_a X_b` and
`Z_b ↦ Z_a Z_b`, i.e. `x_b += x_a` and `z_a += z_b`. This is the exact action of the gate on
Pauli operators; it is used both for propagating stabilisers through the encoder and for
propagating errors through the unencoder (CNOT is self-inverse). -/
def CNOT.act {N : ℕ} (g : CNOT N) (e : Pauli N) : Pauli N :=
  ⟨Function.update e.x g.tgt (e.x g.tgt + e.x g.ctrl),
   Function.update e.z g.ctrl (e.z g.ctrl + e.z g.tgt)⟩

/-- Relabel the qubits of a CNOT along a map `ι`. -/
def CNOT.map {N N' : ℕ} (ι : Fin N → Fin N') (g : CNOT N) : CNOT N' := ⟨ι g.ctrl, ι g.tgt⟩

/-- A layer of CNOT gates (one time step). -/
abbrev Layer (N : ℕ) := List (CNOT N)

/-- A CNOT circuit: a list of layers, applied first to last. -/
abbrev Circuit (N : ℕ) := List (Layer N)

/-- Two gates act on disjoint pairs of qubits. -/
def CNOT.Disjoint {N : ℕ} (g h : CNOT N) : Prop :=
  g.ctrl ≠ h.ctrl ∧ g.ctrl ≠ h.tgt ∧ g.tgt ≠ h.ctrl ∧ g.tgt ≠ h.tgt

/-- A layer is well formed when every gate has distinct control and target and the gates act
on pairwise disjoint qubits, so that the layer has depth one. -/
def Layer.WF {N : ℕ} (L : Layer N) : Prop :=
  (∀ g ∈ L, g.ctrl ≠ g.tgt) ∧ L.Pairwise CNOT.Disjoint

/-- A CNOT circuit is well formed when each of its layers is. -/
def Circuit.WF {N : ℕ} (C : Circuit N) : Prop := ∀ L ∈ C, Layer.WF L

/-- The action of a layer on a Pauli frame. -/
def Layer.act {N : ℕ} (L : Layer N) (e : Pauli N) : Pauli N :=
  List.foldl (fun e g => CNOT.act g e) e L

/-- The action of a circuit on a Pauli frame (layers first to last). -/
def Circuit.act {N : ℕ} (C : Circuit N) (e : Pauli N) : Pauli N :=
  List.foldl (fun e L => Layer.act L e) e C

/-- Whether a layer acts on qubit `q`. -/
def Layer.touches {N : ℕ} (L : Layer N) (q : Fin N) : Prop := ∃ g ∈ L, g.ctrl = q ∨ g.tgt = q

/-- Relabel the qubits of a layer. -/
def Layer.map {N N' : ℕ} (ι : Fin N → Fin N') (L : Layer N) : Layer N' := List.map (CNOT.map ι) L

/-- Relabel the qubits of a circuit. -/
def Circuit.map {N N' : ℕ} (ι : Fin N → Fin N') (C : Circuit N) : Circuit N' :=
  List.map (Layer.map ι) C

/-- The number of CNOT gates of a circuit. -/
def Circuit.gates {N : ℕ} (C : Circuit N) : ℕ := (List.map List.length C).sum

/-- The depth of a circuit: its number of nonempty layers. -/
def Circuit.depth {N : ℕ} (C : Circuit N) : ℕ := (List.filter (fun L : Layer N => !L.isEmpty) C).length

/-- The single-qubit operator `X_q`. -/
def unitX {N : ℕ} (q : Fin N) : Pauli N := ⟨Pi.single q 1, 0⟩

/-- The single-qubit operator `Z_q`. -/
def unitZ {N : ℕ} (q : Fin N) : Pauli N := ⟨0, Pi.single q 1⟩

/-- The binary vector of a list of bits, read as `0`/`1`. -/
def bitOf (b : Bool) : ZMod 2 := if b then 1 else 0

/-- A binary vector as a list of bits (coordinate `i` is the `i`-th entry). -/
def toBits {n : ℕ} (v : Fin n → ZMod 2) : List Bool := List.ofFn fun i => decide (v i = 1)

end LinTimeQEC


