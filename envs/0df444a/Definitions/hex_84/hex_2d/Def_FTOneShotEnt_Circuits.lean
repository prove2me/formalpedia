-- Prove2me | Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
-- name    : FTOneShotEnt_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:47.50049+00:00
-- url     : https://prove2.me/theorems/842d6fa8-84af-5174-ad52-e5aaa8a56655
-- title:
--   Adaptive quantum circuits, Pauli faults and noisy executions $F \bowtie C$; circuits with input and output
-- statement:
--   The circuit model in which every statement of the mission is phrased.
--
--   **Qubits and operators.** The qubits are the elements of a finite set $V$; computational basis states are bit strings $i\in\{0,1\}^V$ and operators are complex matrices indexed by bit strings. For single-qubit matrices $A_v$, the tensor product is $(\bigotimes_v A_v)_{ij}=\prod_v (A_v)_{i_v j_v}$.
--
--   **Paulis modulo phase.** A single-qubit Pauli modulo phase is a pair of bits $(a,b)$, standing for $X^aZ^b$; products of Paulis modulo phase are sums of bit pairs. A Pauli string is a map $P:V\to\{0,1\}^2$ with operator $\bigotimes_v X^{a_v}Z^{b_v}$, and its support is the set of qubits where $P_v\neq I$.
--
--   **Gates.** A gate is one of: an identity (wait location) on a qubit; a preparation of $|0\rangle$ (the reset channel $\rho\mapsto\operatorname{tr}_q(\rho)\otimes|0\rangle\langle0|$, Kraus operators $|0\rangle\langle b|$); a computational-basis measurement of a qubit, whose outcome is recorded under a label $l\in\mathbb N$ and which leaves the qubit in $|x\rangle$; a single-qubit unitary; a two-qubit unitary on an ordered pair of distinct qubits; a classically controlled unitary on a set $S$ of qubits, which applies $U(x)$ on the measurement record $x$ (Eq. (2.1)).
--
--   **Circuits.** A circuit $C=C_D\circ\cdots\circ C_1$ is a list of $D$ layers (Definition 2.2.2). It is *well formed* if every layer is a tensor product of gates acting on a partition of $V$, every unitary is unitary, every classically controlled gate applies a unitary supported on its qubits that depends only on the outcomes of measurements in earlier layers, and the measurement labels are distinct. A circuit is *adaptive* if it contains a classically controlled gate (Definition 2.2.3).
--
--   **Pauli faults and noisy executions.** A Pauli fault is a map $F:[D]\times V\to\mathsf P_1$ assigning a Pauli to every wire $(t,v)$ ($v$ after layer $t$); its support is $\{w: F(w)\not\propto I\}$ (Definition 2.3.1). The noisy execution
--   $$F\bowtie C=(F_D\circ C_D)\circ\cdots\circ(F_1\circ C_1),\qquad F_t(\rho)=\Big(\bigotimes_v F(t,v)\Big)\rho\Big(\bigotimes_v F(t,v)\Big)^\dagger ,$$
--   is the CPTP map on all qubits obtained by summing the branch maps over all measurement records and all reset bits; the ideal action of $C$ is $F\bowtie C$ for the trivial fault.
--
--   **Circuits with input and output (Section 4.1).** A circuit with $N_{\rm in}$ input and $N_{\rm out}$ output qubits takes a state on the input qubits, prepares $|0\rangle$ on all other qubits, runs the circuit and traces out every qubit that is not an output.
--
--   **Gate classes and geometry.** $\mathrm{Cliff}$ consists of $|0\rangle$-preparation, computational-basis measurement, identities, one- and two-qubit Clifford unitaries (unitaries mapping Paulis to Paulis up to phase) and classically controlled Pauli operators of any weight (Section 5.1). A circuit is local on a graph $G$ if every two-qubit gate acts on a pair of neighbours; it is 1D-local if its qubits can be placed on the path graph $P_N$, $N=|V|$, so that this holds, and 2D-local on the grid $G_{\ell_X,\ell_Y}=P_{\ell_X}\square P_{\ell_Y}$ (Section 5.3). The qubit lifespan is at most $K$ if every (re)initialization of a qubit is followed within $K$ layers by a measurement or a new preparation of it, or by the end of the circuit (Section 7.2). Finally, $|\Phi\rangle=(|00\rangle+|11\rangle)/\sqrt2$ and the ideal Bell-pair source $\rho\mapsto\operatorname{tr}(\rho)\,|\Phi\rangle\langle\Phi|$ with no input.
--
--   These objects carry the paper's fault-tolerance constructions: robustness statements compare noisy executions with ideal circuits as CPTP maps.
--
--   **Formalization Note** Layers and wires are $0$-indexed in Lean (wire $w$ is the paper's wire $w+1$). Phases of Paulis are irrelevant for conjugation channels and are dropped. Every measurement carries a label so that classical control survives the paper's circuit moves (inflation, substitution, teleportation), which shift layer positions. The start of the circuit counts as an initialization of every qubit for the lifespan.
-- source:
--   arXiv:2604.05870v1, Sections 2.1-2.3 (pp. 14-16, Eq. (2.1), Definitions 2.2.1-2.2.3, 2.3.1), Section 4.1 (p. 29), Section 5.1 (p. 38), Section 5.3 (p. 51), Section 7.2 (p. 62, cf. p. 11), Theorem 1 (p. 6, the Bell state)

import Mathlib

/-!
# Adaptive quantum circuits, Pauli faults and noisy executions

Circuit model of Harley and König, *Fault-Tolerant One-Shot Entanglement Generation with
Constant-Sized Quantum Devices in the Plane*, arXiv:2604.05870v1: Section 2.1 (circuits as
instruments, Eq. (2.1)), Definitions 2.2.1–2.2.3 (layered and adaptive circuits),
Definition 2.3.1 (Pauli faults on wires and the noisy execution `F ▷◁ C`), Section 4.1
(circuits with quantum input and output), Section 5.1 (the Clifford operations `Cliff`,
`Cliff_na`), Section 5.3 (`G`-locality, path and grid graphs), Section 7.2 (qubit lifespan),
Theorem 1 (the Bell state `|Φ⟩`).

Conventions.
* Qubits are the elements of a finite type `V`; computational basis states are bit strings
  `V → Fin 2`; operators are complex matrices indexed by bit strings.
* Layers and wires are `0`-indexed: layer `t` is the `(t+1)`-st layer of the paper, and the wire
  `(t, v)` is qubit `v` after layer `t` (the paper's wire `(t+1, v)`).
* A Pauli operator modulo phase is a pair of bits `(a, b)`, standing for `X^a Z^b`; the product
  modulo phase is addition of bit pairs.
* Every measurement gate carries a label (a natural number, distinct labels in a well-formed
  circuit); the classical record of a run assigns its outcome to every label, and a classically
  controlled operation reads the record. Circuit transformations that keep the measurement gates
  (inflation, substitution, teleportation) therefore keep the classical control intact.
* A preparation is the reset channel with Kraus operators `|0⟩⟨b|`, `b ∈ {0,1}`; the bit `b` of
  every preparation is summed over. Summing over all records and all reset bits gives the
  circuit's CPTP map with the measurement record discarded.
-/

namespace FTOneShotEnt

open Matrix

/-! ### Operators on registers of qubits -/

/-- Operators on the qubits `V`: complex matrices indexed by computational basis strings. -/
abbrev Op (V : Type*) := Matrix (V → Fin 2) (V → Fin 2) ℂ

/-- The matrix unit `|b⟩⟨c|` on one qubit. -/
def ketbra (b c : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = b ∧ j = c then 1 else 0

/-- Tensor product `⊗_v A v` of single-qubit operators. -/
def tensorOp {V : Type*} [Fintype V] (A : V → Matrix (Fin 2) (Fin 2) ℂ) : Op V :=
  Matrix.of fun i j => ∏ v, A v (i v) (j v)

/-- The single-qubit operator `A` acting on qubit `q` (identity elsewhere). -/
def onQubit {V : Type*} [Fintype V] [DecidableEq V] (q : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Op V :=
  tensorOp (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q A)

/-- The two-qubit operator `U` acting on the ordered pair of distinct qubits `(q₁, q₂)` (first
tensor factor `q₁`), identity elsewhere. -/
def onPair {V : Type*} [Fintype V] [DecidableEq V] (q₁ q₂ : V)
    (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Op V :=
  Matrix.of fun i j => U (i q₁, i q₂) (j q₁, j q₂) *
    ∏ v, (if v = q₁ ∨ v = q₂ then 1 else if i v = j v then 1 else 0)

/-- `A` is supported on the qubits `S`: `A = B ⊗ I` for an operator `B` on the qubits `S`. -/
def IsSupportedOn {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (A : Op V) : Prop :=
  ∃ B : Matrix (S → Fin 2) (S → Fin 2) ℂ, ∀ i j,
    A i j = if (∀ v, v ∉ S → i v = j v) then B (fun v => i v.1) (fun v => j v.1) else 0

/-- Unitary conjugation `ρ ↦ U ρ U†`. -/
def conj {n : Type*} [Fintype n] (U ρ : Matrix n n ℂ) : Matrix n n ℂ := U * ρ * Uᴴ

/-! ### Single-qubit gates and Paulis modulo phase -/

/-- Pauli `X`. -/
def matX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `Y`. -/
def matY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `Z`. -/
def matZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
/-- Hadamard `H`. -/
noncomputable def matH : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ))⁻¹ • !![1, 1; 1, -1]
/-- Phase gate `S = diag(1, i)`. -/
def matS : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]
/-- `T = diag(1, e^{iπ/4})`. -/
noncomputable def matT : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.exp (Complex.I * (Real.pi : ℂ) / 4)]
/-- `CNOT` with control the first and target the second tensor factor. -/
def matCNOT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.2 = j.2 + j.1 then 1 else 0
/-- `SWAP`. -/
def matSWAP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j => if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0

/-- A single-qubit Pauli operator modulo phase: the bit pair `(a, b)` stands for `X^a Z^b`
(`(0,0) = I`, `(1,0) = X`, `(0,1) = Z`, `(1,1) = Y` up to phase). -/
abbrev Pauli := Fin 2 × Fin 2

namespace Pauli
/-- The identity. -/
def I : Pauli := (0, 0)
/-- `X`. -/
def X : Pauli := (1, 0)
/-- `Z`. -/
def Z : Pauli := (0, 1)
/-- `Y` (up to phase `X Z = -i Y`). -/
def Y : Pauli := (1, 1)
/-- The matrix `X^a Z^b` representing the Pauli `(a, b)`. -/
def mat (P : Pauli) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if P.1 = 1 then matX else 1) * (if P.2 = 1 then matZ else 1)
end Pauli

/-- The `n`-qubit Pauli operator `⊗_v P v` (modulo phase). -/
def pauliOp {V : Type*} [Fintype V] (P : V → Pauli) : Op V := tensorOp fun v => (P v).mat

/-- Support of a Pauli string: the qubits on which it is not proportional to the identity. -/
def pauliSupp {V : Type*} [Fintype V] (P : V → Pauli) : Finset V :=
  Finset.univ.filter fun v => P v ≠ Pauli.I

/-- A single-qubit Clifford unitary: unitary and maps Paulis to Paulis up to phase. -/
def IsClifford1 (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ∀ P : Pauli, ∃ Q : Pauli, ∃ c : ℂ, U * P.mat * Uᴴ = c • Q.mat

/-- A two-qubit Clifford unitary: unitary and maps two-qubit Paulis to Paulis up to phase. -/
def IsClifford2 (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
    ∀ P Q : Pauli, ∃ P' Q' : Pauli, ∃ c : ℂ,
      U * Matrix.kroneckerMap (· * ·) P.mat Q.mat * Uᴴ = c • Matrix.kroneckerMap (· * ·) P'.mat Q'.mat

/-! ### Gates, layers and circuits -/

/-- The classical record of a run: the outcome of the measurement with each label. -/
abbrev Record := ℕ → Fin 2

/-- The operations of a circuit (Definition 2.2.1, Sections 2.1, 5.1):
* `idle q` — the identity (wait location) on qubit `q`;
* `prep q` — preparation of `|0⟩` on `q` (the reset channel `ρ ↦ tr_q(ρ) ⊗ |0⟩⟨0|`);
* `meas q l` — measurement of `q` in the computational basis; the outcome is recorded under the
  label `l` and the qubit is left in the post-measurement state `|x⟩`;
* `u1 q U` — a single-qubit unitary `U` on `q`;
* `u2 q₁ q₂ U` — a two-qubit unitary `U` on the ordered pair `(q₁, q₂)`;
* `ctrl S U` — a classically controlled unitary on the qubits `S`: on the record `x` it applies
  the unitary `U x` (Eq. (2.1)). -/
inductive Gate (V : Type*) where
  | idle (q : V)
  | prep (q : V)
  | meas (q : V) (l : ℕ)
  | u1 (q : V) (U : Matrix (Fin 2) (Fin 2) ℂ)
  | u2 (q₁ q₂ : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  | ctrl (S : Finset V) (U : Record → Op V)

namespace Gate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The qubits a gate acts on. -/
def support : Gate V → Finset V
  | idle q => {q}
  | prep q => {q}
  | meas q _ => {q}
  | u1 q _ => {q}
  | u2 q₁ q₂ _ => {q₁, q₂}
  | ctrl S _ => S

/-- The Kraus operator of a gate on the record `x`, with reset bits `y` for the preparations of
its layer (see the module docstring). -/
noncomputable def kraus (x : Record) (y : V → Fin 2) : Gate V → Op V
  | idle _ => 1
  | prep q => onQubit q (ketbra 0 (y q))
  | meas q l => onQubit q (ketbra (x l) (x l))
  | u1 q U => onQubit q U
  | u2 q₁ q₂ U => onPair q₁ q₂ U
  | ctrl _ U => U x

/-- The label of a measurement gate. -/
def measLabel? : Gate V → Option ℕ
  | meas _ l => some l
  | _ => none

/-- The unitary applied by a gate on the record `x` (`1` for preparations and measurements). -/
def unitaryPart (x : Record) : Gate V → Op V
  | idle _ => 1
  | prep _ => 1
  | meas _ _ => 1
  | u1 q U => onQubit q U
  | u2 q₁ q₂ U => onPair q₁ q₂ U
  | ctrl _ U => U x

/-- The gate is adaptive (a classically controlled operation). -/
def IsAdaptive : Gate V → Prop
  | ctrl _ _ => True
  | _ => False

/-- The gate is a one- or two-qubit unitary, the identity, or a classically controlled unitary
(a unitary for every record). -/
def IsUnitaryGate : Gate V → Prop
  | idle _ => True
  | u1 _ _ => True
  | u2 _ _ _ => True
  | ctrl _ _ => True
  | _ => False

/-- The gate is a preparation, a measurement or an identity. -/
def IsPrepMeasIdle : Gate V → Prop
  | idle _ => True
  | prep _ => True
  | meas _ _ => True
  | _ => False

/-- The gate belongs to `Cliff` (Section 5.1): preparation of `|0⟩`, computational-basis
measurement, identities, one- and two-qubit Clifford unitaries, and classically controlled Pauli
operators (of any weight) on its qubits. -/
def IsCliff : Gate V → Prop
  | idle _ => True
  | prep _ => True
  | meas _ _ => True
  | u1 _ U => IsClifford1 U
  | u2 _ _ U => IsClifford2 U
  | ctrl S U => ∀ x, ∃ P : V → Pauli, (∀ v, v ∉ S → P v = Pauli.I) ∧ ∃ c : ℂ, U x = c • pauliOp P

/-- The gate is a classically controlled Pauli operator (an element of `Cliff \ Cliff_na`). -/
def IsAdaptivePauli (g : Gate V) : Prop := g.IsAdaptive ∧ g.IsCliff

/-- The gate is a single-qubit Pauli (up to phase) or an identity. -/
def IsSinglePauli : Gate V → Prop
  | idle _ => True
  | u1 _ U => ∃ P : Pauli, ∃ c : ℂ, U = c • P.mat
  | _ => False

/-- The gate is a one- or two-qubit Clifford unitary or an identity (no preparation, measurement
or classical control). -/
def IsCliffordUnitaryGate : Gate V → Prop
  | idle _ => True
  | u1 _ U => IsClifford1 U
  | u2 _ _ U => IsClifford2 U
  | _ => False

/-- The gate is a preparation, an identity, or a one- or two-qubit Clifford unitary: the
operations of a "(unitary) Clifford circuit" with its state preparations (as `C_prep`, Fig. 30). -/
def IsPrepCliffordUnitary : Gate V → Prop
  | idle _ => True
  | prep _ => True
  | u1 _ U => IsClifford1 U
  | u2 _ _ U => IsClifford2 U
  | _ => False

/-- The gate is a one- or two-qubit operation in the sense of Section 2.5: every gate except a
classically controlled one acts on at most two qubits; a classically controlled gate acts on at
most two qubits, or applies for every record a tensor product of single-qubit operators (up to a
scalar), as a classically controlled Pauli of any weight does. -/
def IsFewQubit : Gate V → Prop
  | ctrl S U => S.card ≤ 2 ∨ ∀ x, ∃ (c : ℂ) (A : V → Matrix (Fin 2) (Fin 2) ℂ), U x = c • tensorOp A
  | _ => True

/-- The gate is local on the graph `G` for the placement `σ` of qubits on vertices (Section 5.3):
a two-qubit gate acts on neighbours; a classically controlled gate acts on at most two qubits
that are pairwise neighbours, or applies for every record a tensor product of single-qubit
operators (up to a scalar); all other gates act on one qubit. -/
def IsLocalGate {W : Type*} (G : SimpleGraph W) (σ : V → W) : Gate V → Prop
  | u2 q₁ q₂ _ => G.Adj (σ q₁) (σ q₂)
  | ctrl S U => (S.card ≤ 2 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj (σ a) (σ b)) ∨
      ∀ x, ∃ (c : ℂ) (A : V → Matrix (Fin 2) (Fin 2) ℂ), U x = c • tensorOp A
  | _ => True

end Gate

/-- The Kraus operator of a layer (its gates act on disjoint qubits) on the record `x` with the
reset bits `y` of the layer. -/
noncomputable def layerKraus {V : Type*} [Fintype V] [DecidableEq V] (L : List (Gate V))
    (x : Record) (y : V → Fin 2) : Op V :=
  (L.map (Gate.kraus x y)).prod

/-- A circuit: a list of operation layers, the first layer first (Definition 2.2.2). -/
structure Circuit (V : Type*) where
  layers : List (List (Gate V))

/-- A Pauli fault on a depth-`D` circuit on the qubits `V`: a Pauli (modulo phase) on every wire
`(t, v)`, `t < D` (Definition 2.3.1). -/
abbrev Fault (D : ℕ) (V : Type*) := Fin D → V → Pauli

/-- The trivial fault. -/
def Fault.one (D : ℕ) (V : Type*) : Fault D V := fun _ _ => Pauli.I

/-- The support of a fault: the wires on which it acts non-trivially. -/
def Fault.supp {D : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (F : Fault D V) :
    Finset (Fin D × V) :=
  Finset.univ.filter fun w => F w.1 w.2 ≠ Pauli.I

/-- The product of faults, wire by wire: `(F₁ · F₂)(w) = F₁(w) F₂(w)` modulo phase. -/
def Fault.mul {D : ℕ} {V : Type*} (F₁ F₂ : Fault D V) : Fault D V := fun t v => F₁ t v + F₂ t v

namespace Circuit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The depth (number of layers). -/
def depth (C : Circuit V) : ℕ := C.layers.length

/-- Layer `t` (empty beyond the depth). -/
def layerAt (C : Circuit V) (t : ℕ) : List (Gate V) := C.layers.getD t []

/-- The gate of layer `t` acting on qubit `v`, if any. -/
def gateAt (C : Circuit V) (t : ℕ) (v : V) : Option (Gate V) :=
  (C.layerAt t).find? fun g => decide (v ∈ g.support)

/-- Qubit `v` is measured in layer `t`. -/
def IsMeasAt (C : Circuit V) (t : ℕ) (v : V) : Prop := ∃ l, Gate.meas v l ∈ C.layerAt t

/-- The labels of all measurements, in time order. -/
def measLabelList (C : Circuit V) : List ℕ := C.layers.flatten.filterMap Gate.measLabel?

/-- The set of measurement labels. -/
def measLabels (C : Circuit V) : Finset ℕ := C.measLabelList.toFinset

/-- The labels of the measurements in the layers before layer `t`. -/
def labelsBefore (C : Circuit V) (t : ℕ) : Finset ℕ :=
  ((C.layers.take t).flatten.filterMap Gate.measLabel?).toFinset

/-- Extension of an assignment of outcomes to the measurement labels of `C` to a record. -/
def extLabels (C : Circuit V) (x : C.measLabels → Fin 2) : Record :=
  fun l => if h : l ∈ C.measLabels then x ⟨l, h⟩ else 0

/-- Qubit `v` is prepared in `|0⟩` in layer `t`. -/
def IsPrepAt (C : Circuit V) (t : ℕ) (v : V) : Prop := Gate.prep v ∈ C.layerAt t

/-- The number of circuit locations `|Loc(C)|`: all gates, wait locations included (Sec. 2.5). -/
def numLoc (C : Circuit V) : ℕ := (C.layers.map List.length).sum

/-- The Kraus operator of the noisy execution `F ▷◁ C` on the record `x` and reset bits `y`:
`(F_D ∘ C_D) ∘ ⋯ ∘ (F_1 ∘ C_1)` with `F_t` the Pauli on the wires after layer `t`. -/
noncomputable def noisyKraus (C : Circuit V) (F : Fault C.depth V) (x : Record)
    (y : Fin C.depth → V → Fin 2) : Op V :=
  ((List.finRange C.depth).map fun t => pauliOp (F t) * layerKraus (C.layerAt t) x (y t)).reverse.prod

/-- The CP map of the noisy execution `F ▷◁ C` for the outcome assignment `x` of the
measurements (an element of the instrument `F ▷◁ C`): the sum over the reset bits of all
preparations. -/
noncomputable def noisyBranch (C : Circuit V) (F : Fault C.depth V) (x : C.measLabels → Fin 2)
    (ρ : Op V) : Op V := by
  classical
  exact ∑ y : Fin C.depth → V → Fin 2,
    if (∀ t v, y t v ≠ 0 → C.IsPrepAt t v) then conj (C.noisyKraus F (C.extLabels x) y) ρ else 0

/-- The noisy execution `F ▷◁ C` as a CPTP map on all qubits (Definition 2.3.1), with the
measurement record discarded. -/
noncomputable def noisyChannel (C : Circuit V) (F : Fault C.depth V) (ρ : Op V) : Op V :=
  ∑ x : C.measLabels → Fin 2, C.noisyBranch F x ρ

/-- The ideal action of the circuit as a CPTP map. -/
noncomputable def channel (C : Circuit V) : Op V → Op V := C.noisyChannel (Fault.one _ V)

/-- Well-formedness of a gate in layer `t` of `C`: unitaries are unitary, a two-qubit gate acts
on two distinct qubits, and a classically controlled gate applies, for every record, a unitary
supported on its qubits that depends only on the outcomes of measurements in earlier layers. -/
def gateWF (C : Circuit V) (t : ℕ) : Gate V → Prop
  | Gate.idle _ => True
  | Gate.prep _ => True
  | Gate.meas _ _ => True
  | Gate.u1 _ U => U ∈ Matrix.unitaryGroup (Fin 2) ℂ
  | Gate.u2 q₁ q₂ U => q₁ ≠ q₂ ∧ U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ
  | Gate.ctrl S U =>
      (∀ x, U x ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧ IsSupportedOn S (U x)) ∧
        ∀ x y : Record, (∀ l ∈ C.labelsBefore t, x l = y l) → U x = U y

/-- A layer is a tensor product over a partition of the qubits (Definition 2.2.2): the gates
act on pairwise disjoint sets of qubits covering every qubit. -/
def IsPartitionLayer (L : List (Gate V)) : Prop :=
  L.Pairwise (fun g h => Disjoint g.support h.support) ∧ ∀ v, ∃ g ∈ L, v ∈ g.support

/-- A well-formed circuit (Definitions 2.2.1–2.2.3): every layer is a tensor product over a
partition of the qubits, every gate is well formed, and the measurement labels are distinct. -/
def WellFormed (C : Circuit V) : Prop :=
  (∀ t < C.depth, IsPartitionLayer (C.layerAt t) ∧ ∀ g ∈ C.layerAt t, C.gateWF t g) ∧
    C.measLabelList.Nodup

/-- `C` is composed of `Cliff` (an adaptive Clifford circuit, Section 5.1). -/
def IsCliffordCircuit (C : Circuit V) : Prop :=
  C.WellFormed ∧ ∀ t, ∀ g ∈ C.layerAt t, g.IsCliff

/-- `C` is non-adaptive (composed of `Cliff_na` when Clifford): no classically controlled gate. -/
def IsNonAdaptive (C : Circuit V) : Prop := ∀ t, ∀ g ∈ C.layerAt t, ¬ g.IsAdaptive

/-- `C` is non-adaptive except for its last layer, which consists of adaptive Pauli corrections
(and identities). -/
def IsAdaptiveOnlyInLastLayer (C : Circuit V) : Prop :=
  (∀ t, t + 1 < C.depth → ∀ g ∈ C.layerAt t, ¬ g.IsAdaptive) ∧
    ∀ g ∈ C.layerAt (C.depth - 1), g.IsAdaptivePauli ∨ ∃ q, g = Gate.idle q

/-- A unitary Clifford circuit: only one- and two-qubit Clifford unitaries and identities. -/
def IsUnitaryClifford (C : Circuit V) : Prop :=
  C.WellFormed ∧ ∀ t, ∀ g ∈ C.layerAt t, g.IsCliffordUnitaryGate

/-- A "(unitary) Clifford circuit" in the sense of Sections 6–8: state preparations, identities,
one- and two-qubit Clifford unitaries; no measurement and no classical control. -/
def IsPrepUnitaryClifford (C : Circuit V) : Prop :=
  C.WellFormed ∧ ∀ t, ∀ g ∈ C.layerAt t, g.IsPrepCliffordUnitary

/-- The interaction graph: the pairs of qubits acted on by a two-qubit gate. -/
def interactionEdges (C : Circuit V) : Set (Sym2 V) :=
  {e | ∃ t q₁ q₂ U, Gate.u2 q₁ q₂ U ∈ C.layerAt t ∧ e = s(q₁, q₂)}

/-- `C` is local on the graph `G` with respect to the placement `σ` of qubits on vertices: every
two-qubit gate acts on a pair of neighbours, and every classically controlled gate either acts on
at most two qubits, pairwise neighbours, or applies for every record a tensor product of
single-qubit operators (as a classically controlled Pauli of any weight does). -/
def IsLocalOn {W : Type*} (G : SimpleGraph W) (σ : V → W) (C : Circuit V) : Prop :=
  ∀ t, ∀ g ∈ C.layerAt t, g.IsLocalGate G σ

/-- Every operation of `C` is a one- or two-qubit operation (Section 2.5), a classically controlled
tensor product of single-qubit operators counting as such. -/
def HasFewQubitOps (C : Circuit V) : Prop := ∀ t, ∀ g ∈ C.layerAt t, g.IsFewQubit

/-- `C` is `G`-local for a graph on its own qubits (Section 5.3; `N(C) = |V|` by construction). -/
def IsGLocal (G : SimpleGraph V) (C : Circuit V) : Prop := C.IsLocalOn G id

/-- `C` is 1D-local: its qubits can be placed on the path graph `P_N`, `N = N(C)`, so that every
two-qubit gate acts on neighbours (Sections 3.3.2, 5.3). -/
def Is1DLocal (C : Circuit V) : Prop :=
  ∃ σ : V ≃ Fin (Fintype.card V), C.IsLocalOn (SimpleGraph.pathGraph (Fintype.card V)) σ

end Circuit

/-! ### Circuits with quantum input and output (Section 4.1) -/

/-- Embedding of a state of the qubits `W` into the qubits `V` along `ι`, the remaining qubits
in `|0⟩`. -/
def embedState {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V] (ι : W ↪ V) (ρ : Op W) :
    Op V :=
  Matrix.of fun i j =>
    if (∀ v, (∀ w, ι w ≠ v) → i v = 0 ∧ j v = 0) then ρ (fun w => i (ι w)) (fun w => j (ι w))
    else 0

/-- Partial trace of all qubits outside the image of `ι`. -/
def ptraceTo {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V] [DecidableEq W] (ι : W ↪ V)
    (M : Op V) : Op W :=
  Matrix.of fun a b => ∑ i : V → Fin 2, ∑ j : V → Fin 2,
    if ((fun w => i (ι w)) = a ∧ (fun w => j (ι w)) = b ∧ ∀ v, (∀ w, ι w ≠ v) → i v = j v)
    then M i j else 0

/-- The channel on the qubits `W` obtained from a channel `Φ` on `V ⊇ ι(W)` by preparing the
extra qubits in `|0⟩` and tracing them out afterwards. -/
def restrictChannel {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V] [DecidableEq W]
    (ι : W ↪ V) (Φ : Op V → Op V) : Op W → Op W :=
  fun ρ => ptraceTo ι (Φ (embedState ι ρ))

/-- A circuit with `Nin` input and `Nout` output qubits (Section 4.1): the input qubits are
`inp`, all other qubits start in `|0⟩`, and the output qubits `out` are kept while all other
qubits are traced out at the end. A classical output sample of a measured qubit is carried by its
post-measurement basis state when that qubit is listed among the outputs. -/
structure IOCircuit (V : Type*) (Nin Nout : ℕ) where
  circ : Circuit V
  inp : Fin Nin ↪ V
  out : Fin Nout ↪ V

namespace IOCircuit

variable {V : Type*} [Fintype V] [DecidableEq V] {Nin Nout : ℕ}

/-- The noisy execution `F ▷◁ C` as a CPTP map from the input to the output qubits. -/
noncomputable def noisyIO (C : IOCircuit V Nin Nout) (F : Fault C.circ.depth V) :
    Op (Fin Nin) → Op (Fin Nout) :=
  fun ρ => ptraceTo C.out (C.circ.noisyChannel F (embedState C.inp ρ))

/-- The ideal CPTP map from the input to the output qubits. -/
noncomputable def ioChannel (C : IOCircuit V Nin Nout) : Op (Fin Nin) → Op (Fin Nout) :=
  C.noisyIO (Fault.one _ V)

/-- The qubit lifespan is at most `K` (Section 7.2, p. 62; cf. p. 11): every (re)initialization
of a qubit — an explicit preparation in layer `s`, or the start of the circuit (taken as layer
`-1`), for every qubit — is followed within `K` layers by a measurement or a new preparation of
that qubit, or by the end of the circuit. -/
def LifespanLE (C : IOCircuit V Nin Nout) (K : ℕ) : Prop :=
  (∀ v, ∃ r, r + 1 ≤ K ∧ (C.circ.IsMeasAt r v ∨ C.circ.IsPrepAt r v ∨ r = C.circ.depth)) ∧
    ∀ s v, s < C.circ.depth → C.circ.IsPrepAt s v →
      ∃ r, s < r ∧ r ≤ s + K ∧ (C.circ.IsMeasAt r v ∨ C.circ.IsPrepAt r v ∨ r = C.circ.depth)

end IOCircuit

/-! ### Geometry -/

/-- The grid graph `G_{ℓX,ℓY} = P_{ℓX} □ P_{ℓY}` (Section 5.3, Theorem 1). -/
abbrev gridGraph (ℓX ℓY : ℕ) : SimpleGraph (Fin ℓX × Fin ℓY) :=
  SimpleGraph.boxProd (SimpleGraph.pathGraph ℓX) (SimpleGraph.pathGraph ℓY)

/-- The smallest distance in `G` between two distinct sites of a family `Q : Fin n → W` is
between `lo` and `hi` ("the sites have pairwise distance `Θ(·)`"): every two distinct sites are at
distance at least `lo`, and (if there are two sites) some two are at distance at most `hi`. -/
def MinPairwiseDistBetween {W : Type*} (G : SimpleGraph W) {n : ℕ} (Q : Fin n → W)
    (lo hi : ℝ) : Prop :=
  (∀ i j, i ≠ j → lo ≤ (G.dist (Q i) (Q j) : ℝ)) ∧
    (2 ≤ n → ∃ i j, i ≠ j ∧ (G.dist (Q i) (Q j) : ℝ) ≤ hi)

/-! ### The Bell state -/

/-- The Bell state `|Φ⟩ = (|00⟩ + |11⟩)/√2` on two qubits indexed by `Fin 2` (qubit `0` is `Q₁`). -/
noncomputable def bellVec : (Fin 2 → Fin 2) → ℂ :=
  fun b => if b 0 = b 1 then ((Real.sqrt 2 : ℂ))⁻¹ else 0

/-- The density matrix `|Φ⟩⟨Φ|`. -/
noncomputable def bellState : Op (Fin 2) := Matrix.of fun i j => bellVec i * star (bellVec j)

/-- The ideal channel of a Bell-pair source with no input: `ρ ↦ tr(ρ) |Φ⟩⟨Φ|` (with no input
qubit, `ρ` is a `1 × 1` matrix). -/
noncomputable def bellSource : Op (Fin 0) → Op (Fin 2) := fun ρ => (Matrix.trace ρ) • bellState

end FTOneShotEnt


