-- Prove2me | Definitions.hex_f6.hex_f8.Def_UFThreshold_SurfaceCircuit
-- name    : UFThreshold_SurfaceCircuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:24.163481+00:00
-- url     : https://prove2.me/theorems/f6f8f554-1580-5ecc-8e0d-b7fa80c8f174
-- title:
--   Rotated surface code, its syndrome extraction circuit and the circuit-level local stochastic Pauli model
-- statement:
--   **Code.** The distance-$d$ rotated surface code has data qubits $(x,y)\in\{0,\dots,d-1\}^2$. A face is labelled by the lower-left corner $(x,y)\in\{-1,\dots,d-1\}^2$ of the unit square $S(x,y)$ and has type $X$ if $x+y$ is odd and type $Z$ if $x+y$ is even. The faces are the bulk squares ($0\le x,y\le d-2$), the $X$-type squares with $x\in\{-1,d-1\}$ and the $Z$-type squares with $y\in\{-1,d-1\}$; each is supported on its corners inside the grid (four qubits in the bulk, two for the boundary digons). The stabilizer generators are $X_f=\prod_{q\in f}X_q$ for $X$ faces and $Z_f=\prod_{q\in f}Z_q$ for $Z$ faces. Each face has a measurement qubit at $\vec r_f=(x+\tfrac12,y+\tfrac12)$.
--
--   **Circuit.** One round consists of a reset step ($X$-face measurement qubits to $|+\rangle$, $Z$-face ones to $|0\rangle$), four CNOT steps and a measurement step ($X$ faces in the $X$ basis, $Z$ faces in the $Z$ basis). In CNOT step $j=1,2,3,4$ the measurement qubit of an $X$ face controls a CNOT onto its data qubit at corner offset $\mathrm{LT},\mathrm{LB},\mathrm{RT},\mathrm{RB}$, respectively, and the data qubit at offset $\mathrm{LT},\mathrm{RT},\mathrm{LB},\mathrm{RB}$ controls a CNOT onto the measurement qubit of a $Z$ face, whenever that data qubit exists ((S6)-(S10)). The round is repeated $d$ times, with outcomes $m_{f,i}$, and all data qubits are finally measured in the $Z$ basis. The memory experiment starts from the logical state $|0\rangle_L$, prepared without noise.
--
--   **Faults and noise.** A location is an operation on a measurement qubit (reset, CNOT, measurement) in a given round and step, an idle slot of any qubit in a given round and step, or a final data measurement. A fault configuration places a Pauli operator on the qubits of each location: after resets, CNOTs and idle slots, and before measurements. The outcome flips are obtained by propagating these Paulis through the Clifford circuit (Pauli-frame propagation); $Y$ acts as simultaneous $X$ and $Z$. The logical $Z$ outcome is the parity of the final readout along the column $x=0$. The **circuit-level local stochastic Pauli error model of rate $p$** is the class of all probability distributions of fault configurations whose random set $F$ of faulty locations satisfies
--
--   $$
--   \mathbb P[F\supseteq S]\le p^{|S|}\qquad\text{for every set } S \text{ of locations.}
--   $$
--
--   This is the noisy circuit on which the threshold theorems are stated.
--
--   **Formalization Note** Qubits are indexed from $0$, as (S2) and (S5) require (the text's $\{1,\dots,d\}^2$ is inconsistent with the digons $D_y(0,2i)$ and the coordinates (S5)). For odd $d$ the face rule gives exactly (S2)-(S4); for even $d$ it gives the rotated layout the paper refers to ("all the arguments can be extended to the case when $d$ is even", p. 15). Paulis are binary symplectic $(x,z)$ bits; a configuration is a function from locations to Paulis on all qubits, of which only the location's support acts, and a location is faulty when that part is not the identity. Every idle qubit-step is a location, which allows more faults than the gate locations alone (a model on the gate locations is a model here with no idle faults). The paper gives no explicit list of locations.
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Setting pp. 2-3; Definition 1, p. 3; Supplementary Information S1, eqs. (S1)-(S12), pp. 15-16

import Mathlib

/-!
The rotated surface code, its syndrome extraction circuit, circuit-level Pauli faults and the
circuit-level local stochastic Pauli error model (Yoshida, Lake, Yamasaki, arXiv:2602.20238v2,
Setting pp. 2-3, Definition 1 p. 3, Supplementary Information S1 eqs. (S1)-(S12), pp. 15-16).

**Layout.** Data qubits are `(x, y) ∈ {0, …, d-1}²` (`Fin d × Fin d`). A face is labelled by the
lower-left corner `(x, y) ∈ {-1, …, d-1}²` of the unit square `S(x, y)`; its type is `X` if
`x + y` is odd and `Z` if `x + y` is even (S2). The faces are the bulk squares
(`0 ≤ x, y ≤ d-2`), the `X`-type squares with `x ∈ {-1, d-1}` (left/right digons) and the `Z`-type
squares with `y ∈ {-1, d-1}` (bottom/top digons), each supported on its corners inside the grid.
For odd `d` these are exactly the faces (S2)-(S4) (with qubits indexed from 0, as (S2) and (S5)
require); the same rule gives the rotated layout for even `d`. The measurement qubit of the face
with corner `(x, y)` sits at `r_f = (x + 1/2, y + 1/2)` (S5).

**Circuit.** One round: reset step (X-face ancillas to `|+⟩`, Z-face ancillas to `|0⟩`), four
CNOT steps (S6)-(S9), measurement step (X-face ancillas in the X basis, Z-face ancillas in the
Z basis). In CNOT step `j` the ancilla of an X face controls a CNOT onto its data qubit at offset
`LT, LB, RT, RB` (`j = 1, 2, 3, 4`), and the data qubit at offset `LT, RT, LB, RB` controls a
CNOT onto the ancilla of a Z face; a CNOT is applied exactly when that data qubit exists (this is
(S6)-(S9) face by face). The round is repeated `d` times (rounds `0, …, d-1` here,
`1, …, d` in the paper) and all data qubits are then measured in the Z basis.

**Faults.** Locations: every (round, step, face) operation on an ancilla (reset, CNOT — whose
support also contains its data qubit —, measurement), every (round, step, qubit) idle slot, and
every final data measurement. A fault configuration assigns a Pauli (binary symplectic `(x, z)`
bits) to the qubits of each location; it is inserted after resets, CNOTs and idles and before
measurements. Measurement-outcome flips are computed by Pauli-frame propagation through the
Clifford circuit, which is the exact effect of Pauli faults on outcomes of a Clifford circuit
(`Y` is simultaneous `X` and `Z`).
-/

set_option autoImplicit false

open scoped ENNReal

namespace UFThreshold

/-- Data qubits `(x, y) ∈ {0, …, d-1}²`. -/
abbrev DataQ (d : ℕ) := Fin d × Fin d

/-- Corner coordinates `(x, y) = (i - 1, j - 1) ∈ {-1, …, d-1}²` of a face index `(i, j)`. -/
def cornerX {d : ℕ} (ij : Fin (d + 1) × Fin (d + 1)) : ℤ := (ij.1 : ℤ) - 1

/-- See `cornerX`. -/
def cornerY {d : ℕ} (ij : Fin (d + 1) × Fin (d + 1)) : ℤ := (ij.2 : ℤ) - 1

/-- The face rule (S2): bulk squares, X-type squares at `x ∈ {-1, d-1}` and Z-type squares at
`y ∈ {-1, d-1}`. -/
def IsFaceIdx (d : ℕ) (ij : Fin (d + 1) × Fin (d + 1)) : Prop :=
  (0 ≤ cornerX ij ∧ cornerX ij ≤ (d : ℤ) - 2 ∧ 0 ≤ cornerY ij ∧ cornerY ij ≤ (d : ℤ) - 2) ∨
  ((cornerX ij + cornerY ij) % 2 = 1 ∧ (cornerX ij = -1 ∨ cornerX ij = (d : ℤ) - 1) ∧
      0 ≤ cornerY ij ∧ cornerY ij ≤ (d : ℤ) - 2) ∨
  ((cornerX ij + cornerY ij) % 2 = 0 ∧ (cornerY ij = -1 ∨ cornerY ij = (d : ℤ) - 1) ∧
      0 ≤ cornerX ij ∧ cornerX ij ≤ (d : ℤ) - 2)

instance (d : ℕ) : DecidablePred (IsFaceIdx d) := fun ij => by
  unfold IsFaceIdx; infer_instance

/-- The faces `F = F_X ⊔ F_Z` of the distance-`d` rotated surface code. -/
def Face (d : ℕ) := {ij : Fin (d + 1) × Fin (d + 1) // IsFaceIdx d ij}

instance (d : ℕ) : Fintype (Face d) := Subtype.fintype _
instance (d : ℕ) : DecidableEq (Face d) := Subtype.instDecidableEq

/-- Corner `x`-coordinate of a face. -/
def Face.x {d : ℕ} (f : Face d) : ℤ := cornerX f.1

/-- Corner `y`-coordinate of a face. -/
def Face.y {d : ℕ} (f : Face d) : ℤ := cornerY f.1

/-- `f ∈ F_X` (`x + y` odd); otherwise `f ∈ F_Z`. -/
def Face.IsX {d : ℕ} (f : Face d) : Prop := (f.x + f.y) % 2 = 1

instance {d : ℕ} (f : Face d) : Decidable f.IsX := by unfold Face.IsX; infer_instance

/-- The data qubits of a face: the corners of `S(x, y)` inside the grid ((S3), (S4)). -/
def Face.Contains {d : ℕ} (f : Face d) (q : DataQ d) : Prop :=
  ((q.1 : ℤ) = f.x ∨ (q.1 : ℤ) = f.x + 1) ∧ ((q.2 : ℤ) = f.y ∨ (q.2 : ℤ) = f.y + 1)

/-- Qubits of the circuit: data qubits and one measurement qubit per face. -/
abbrev Qubit (d : ℕ) := DataQ d ⊕ Face d

/-- Corner offset of the data qubit addressed in CNOT step `j` (`j = 0, 1, 2, 3` for the paper's
steps (S6)-(S9)): X faces use `LT, LB, RT, RB`, Z faces use `LT, RT, LB, RB` ((S6)-(S10)), where
`LT = (0, 1)`, `LB = (0, 0)`, `RT = (1, 1)`, `RB = (1, 0)` relative to the corner. -/
def cnotOffset (isX : Bool) (j : Fin 4) : ℤ × ℤ :=
  if isX then ![(0, 1), (0, 0), (1, 1), (1, 0)] j else ![(0, 1), (1, 1), (0, 0), (1, 0)] j

/-- In CNOT step `j`, face `f` interacts with data qubit `q`. -/
def IsCnotPair {d : ℕ} (f : Face d) (j : Fin 4) (q : DataQ d) : Prop :=
  (q.1 : ℤ) = f.x + (cnotOffset (decide f.IsX) j).1 ∧ (q.2 : ℤ) = f.y + (cnotOffset (decide f.IsX) j).2

/-- A Pauli frame (or Pauli operator up to phase) in binary symplectic form: `(x, z)` bits per qubit. -/
abbrev Frame (d : ℕ) := Qubit d → ZMod 2 × ZMod 2

open Classical in
/-- Conjugation by CNOT step `j` (also the propagation of a Pauli frame through it): for an X face,
`CNOT(ancilla → data)` (`x_data += x_anc`, `z_anc += z_data`); for a Z face,
`CNOT(data → ancilla)` (`x_anc += x_data`, `z_data += z_anc`). The CNOTs of a step act on
disjoint pairs. -/
noncomputable def cnotLayer {d : ℕ} (j : Fin 4) (fr : Frame d) : Frame d
  | Sum.inl q =>
      ((fr (Sum.inl q)).1 +
          ∑ f ∈ Finset.univ.filter (fun f : Face d => f.IsX ∧ IsCnotPair f j q), (fr (Sum.inr f)).1,
        (fr (Sum.inl q)).2 +
          ∑ f ∈ Finset.univ.filter (fun f : Face d => ¬ f.IsX ∧ IsCnotPair f j q), (fr (Sum.inr f)).2)
  | Sum.inr f =>
      ((fr (Sum.inr f)).1 +
          (if f.IsX then 0 else
            ∑ q ∈ Finset.univ.filter (fun q : DataQ d => IsCnotPair f j q), (fr (Sum.inl q)).1),
        (fr (Sum.inr f)).2 +
          (if f.IsX then
            ∑ q ∈ Finset.univ.filter (fun q : DataQ d => IsCnotPair f j q), (fr (Sum.inl q)).2
          else 0))

/-- Circuit locations: `(round, step, face)` operations on ancillas (step 0 reset, steps 1-4 CNOT,
step 5 measurement), `(round, step, qubit)` idle slots, and the final data measurements. -/
abbrev Loc (d : ℕ) := (Fin d × Fin 6 × Face d) ⊕ (Fin d × Fin 6 × Qubit d) ⊕ DataQ d

/-- The qubits acted on at a location. A CNOT-step location of face `f` also contains the data
qubit of its CNOT. -/
def InSupport {d : ℕ} : Loc d → Qubit d → Prop
  | Sum.inl (_, j, f), q =>
      q = Sum.inr f ∨ (1 ≤ j.val ∧ j.val ≤ 4 ∧
        ∃ q' : DataQ d, q = Sum.inl q' ∧ IsCnotPair f ⟨(j.val - 1) % 4, Nat.mod_lt _ (by norm_num)⟩ q')
  | Sum.inr (Sum.inl (_, _, q')), q => q = q'
  | Sum.inr (Sum.inr q'), q => q = Sum.inl q'

/-- A fault configuration: a Pauli (symplectic bits) at every location; only the bits on the
location's support act. -/
abbrev Config (d : ℕ) := Loc d → Qubit d → ZMod 2 × ZMod 2

open Classical in
/-- The Pauli inserted at location `ℓ` by the configuration `c`, as a frame. -/
noncomputable def faultAt {d : ℕ} (c : Config d) (ℓ : Loc d) : Frame d :=
  fun q => if InSupport ℓ q then c ℓ q else 0

/-- Location `ℓ` is faulty in `c`: a non-identity Pauli acts on its support. -/
def IsFaulty {d : ℕ} (c : Config d) (ℓ : Loc d) : Prop :=
  ∃ q, InSupport ℓ q ∧ c ℓ q ≠ 0

/-- The set `F` of faulty locations of a configuration. -/
def faultySet {d : ℕ} (c : Config d) : Set (Loc d) := {ℓ | IsFaulty c ℓ}

/-- Faults at the ancilla operations of step `j` of round `r` (zero for `r ≥ d`). -/
noncomputable def opFaults {d : ℕ} (c : Config d) (r : ℕ) (j : Fin 6) : Frame d :=
  fun q => if h : r < d then ∑ f : Face d, faultAt c (Sum.inl (⟨r, h⟩, j, f)) q else 0

/-- Idle faults at step `j` of round `r` (zero for `r ≥ d`). -/
noncomputable def idleFaults {d : ℕ} (c : Config d) (r : ℕ) (j : Fin 6) : Frame d :=
  fun q => if h : r < d then ∑ q' : Qubit d, faultAt c (Sum.inr (Sum.inl (⟨r, h⟩, j, q'))) q else 0

/-- Reset of all measurement qubits: their frame is cleared. -/
def resetAncillas {d : ℕ} (fr : Frame d) : Frame d
  | Sum.inl q => fr (Sum.inl q)
  | Sum.inr _ => 0

/-- Frame after the reset step and the four CNOT steps of round `r`, starting from `fr0`. -/
noncomputable def frameAfterCnots {d : ℕ} (c : Config d) (r : ℕ) (fr0 : Frame d) : Frame d :=
  let f0 := resetAncillas fr0 + opFaults c r 0 + idleFaults c r 0
  let f1 := cnotLayer 0 f0 + opFaults c r 1 + idleFaults c r 1
  let f2 := cnotLayer 1 f1 + opFaults c r 2 + idleFaults c r 2
  let f3 := cnotLayer 2 f2 + opFaults c r 3 + idleFaults c r 3
  cnotLayer 3 f3 + opFaults c r 4 + idleFaults c r 4

/-- Frame just before the measurements of round `r` (measurement faults inserted). -/
noncomputable def preMeasFrame {d : ℕ} (c : Config d) (r : ℕ) (fr0 : Frame d) : Frame d :=
  frameAfterCnots c r fr0 + opFaults c r 5

/-- Frame at the start of round `r` (the logical `|0⟩_L` is prepared noiselessly: zero frame). -/
noncomputable def roundStartFrame {d : ℕ} (c : Config d) : ℕ → Frame d
  | 0 => 0
  | r + 1 => preMeasFrame c r (roundStartFrame c r) + idleFaults c r 5

/-- Flip `m_{f,r}` of the measurement outcome of face `f` in round `r` (0-based): the `z` bit of an
X-face ancilla (X-basis measurement) or the `x` bit of a Z-face ancilla (Z-basis measurement). -/
noncomputable def measFlip {d : ℕ} (c : Config d) (f : Face d) (r : ℕ) : ZMod 2 :=
  if f.IsX then (preMeasFrame c r (roundStartFrame c r) (Sum.inr f)).2
  else (preMeasFrame c r (roundStartFrame c r) (Sum.inr f)).1

/-- Flip of the final Z-basis readout of data qubit `q`. -/
noncomputable def finalFlip {d : ℕ} (c : Config d) (q : DataQ d) : ZMod 2 :=
  (roundStartFrame c d (Sum.inl q) + faultAt c (Sum.inr (Sum.inr q)) (Sum.inl q)).1

open Classical in
/-- Flip of the logical `Z` outcome: parity of the final readout along the logical-`Z`
representative `Z` on the column `x = 0`. -/
noncomputable def obsFlip {d : ℕ} (c : Config d) : ZMod 2 :=
  ∑ q ∈ Finset.univ.filter (fun q : DataQ d => q.1.val = 0), finalFlip c q

/-- The circuit-level local stochastic Pauli error model of rate `p` (p. 2-3): a distribution of
fault configurations with `P[F ⊇ S] ≤ p^{|S|}` for every set `S` of locations. -/
def IsLocalStochastic {d : ℕ} (μ : PMF (Config d)) (p : ℝ) : Prop :=
  ∀ S : Finset (Loc d), μ.toOuterMeasure {c | ∀ ℓ ∈ S, IsFaulty c ℓ} ≤ ENNReal.ofReal (p ^ S.card)

end UFThreshold


