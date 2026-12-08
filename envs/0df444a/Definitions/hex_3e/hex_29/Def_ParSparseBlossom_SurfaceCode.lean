-- Prove2me | Definitions.hex_3e.hex_29.Def_ParSparseBlossom_SurfaceCode
-- name    : ParSparseBlossom_SurfaceCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:27.216482+00:00
-- url     : https://prove2.me/theorems/3e2918de-3422-5eab-9e61-341bfdd5bb30
-- title:
--   The rotated surface-code memory window with $r$ rounds and its weighted detector graph (X and Z errors, boundary vertices)
-- statement:
--   The $[[d^2,1,d]]$ rotated surface code with open boundaries: data qubits $(x,y)\in\{0,\dots,d-1\}^2$; faces labelled by the lower-left corner of a unit square, of type X when $x+y$ is odd and Z when even (bulk squares, X-type squares on the left/right edges, Z-type squares on the top/bottom edges). One measurement qubit per face. A round of syndrome extraction is a reset step, four CNOT steps (X faces control CNOTs onto their data qubits in the order LT, LB, RT, RB; Z-face ancillas are targets of their data qubits in the order LT, RT, LB, RB) and a measurement step; the window has $r$ rounds followed by a Z-basis readout of all data qubits (memory of $|0\rangle_L$). Circuit locations are the ancilla operations, the idle slots and the final data measurements; a fault is a Pauli at a location, propagated through the Clifford circuit.
--
--   **Detectors** (p. 3: parities of syndrome outcomes along the time direction): for a face $f$ and $0<i<r$, $m_{f,i-1}\oplus m_{f,i}$; for a Z face also $m_{f,0}$ ($i=0$) and the final-readout detector $m_{f,r-1}\oplus(\text{parity of its final data outcomes})$ ($i=r$). An X face has no detector at $i=0$ (its first outcome is random for $|0\rangle_L$) or $i=r$.
--
--   **Detector graph** (p. 3): vertices are the detectors and one boundary vertex per detector; an edge joins two detectors that some single X or single Z error flips (exactly those two), and a detector to its boundary vertex when some single X or Z error flips it alone. `surfW d r w` is this graph with edge weights $w$ and boundary vertices; `SurfWeights d r W w` says every edge weight is an even integer in $\{2,4,\dots,W\}$ (the scaling of p. 4). The MWEM problem of p. 3 on this graph is `WGraph.IsMWEM` of the imported clustering module.
--
--   **Formalization Note** The paper prints no syndrome-extraction circuit and builds on Ref. [8]; this module uses the circuit of Ref. [8], Supplementary Information S1, with the number of rounds $r$ as a parameter and both X- and Z-error edges in one graph. The published definitions `UFThreshold.SurfaceCircuit` and `UFThreshold.DetectorGraph` fix $r=d$ and split the X and Z sectors, so they are not reused.
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Results, "Decoding task", p. 3; weights (2)-(3), pp. 3-4; circuit of Ref. [8] (arXiv:2602.20238v2, Supplementary Information S1)

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering

/-!
The decoding window of *Sparse-Blossom Decoding in `o(1)` Time* (Mikami, Yamasaki,
arXiv:2609.12262v1, Results, "Decoding task", p. 3; Methods, Eq. (9), p. 9): the
`[[n = d², 1, d]]` rotated surface code with open boundaries, `nr` rounds of syndrome extraction
followed by a transversal data readout, circuit-level Pauli faults, detectors, and the detector
graph with both `X`- and `Z`-error edges and one boundary vertex per detector.

The paper prints no syndrome-extraction circuit; it builds on Ref. [8] (Yoshida, Lake, Yamasaki,
arXiv:2602.20238). The circuit below is the circuit of Ref. [8], Supplementary Information S1
(S2)-(S10), with the number of rounds `nr` as a parameter (Ref. [8] fixes `nr = d`).

**Layout.** Data qubits are `(x, y) ∈ {0, …, d-1}²`. A face is labelled by the lower-left corner
`(x, y) ∈ {-1, …, d-1}²` of the unit square `S(x, y)`; its type is `X` if `x + y` is odd and
`Z` if `x + y` is even. The faces are the bulk squares (`0 ≤ x, y ≤ d-2`), the `X`-type squares
with `x ∈ {-1, d-1}` and the `Z`-type squares with `y ∈ {-1, d-1}`, each supported on its corners
inside the grid.

**Circuit.** One round: reset step (X-face ancillas to `|+⟩`, Z-face ancillas to `|0⟩`), four
CNOT steps, measurement step. In CNOT step `j` the ancilla of an X face controls a CNOT onto its
data qubit at offset `LT, LB, RT, RB` (`j = 1, 2, 3, 4`), and the data qubit at offset
`LT, RT, LB, RB` controls a CNOT onto the ancilla of a Z face. The round is repeated `nr` times
(rounds `0, …, nr-1`) and all data qubits are then measured in the Z basis (memory of `|0⟩_L`).

**Faults.** Locations: every (round, step, face) operation on an ancilla, every
(round, step, qubit) idle slot, and every final data measurement. Measurement-outcome flips are
computed by Pauli-frame propagation through the Clifford circuit.
-/

set_option autoImplicit false

open scoped ENNReal

namespace ParSparseBlossom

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

/-- Circuit locations of an `nr`-round window: `(round, step, face)` operations on ancillas
(step 0 reset, steps 1-4 CNOT, step 5 measurement), `(round, step, qubit)` idle slots, and the
final data measurements. -/
abbrev Loc (d nr : ℕ) := (Fin nr × Fin 6 × Face d) ⊕ (Fin nr × Fin 6 × Qubit d) ⊕ DataQ d

/-- The qubits acted on at a location. A CNOT-step location of face `f` also contains the data
qubit of its CNOT. -/
def InSupport {d nr : ℕ} : Loc d nr → Qubit d → Prop
  | Sum.inl (_, j, f), q =>
      q = Sum.inr f ∨ (1 ≤ j.val ∧ j.val ≤ 4 ∧
        ∃ q' : DataQ d, q = Sum.inl q' ∧ IsCnotPair f ⟨(j.val - 1) % 4, Nat.mod_lt _ (by norm_num)⟩ q')
  | Sum.inr (Sum.inl (_, _, q')), q => q = q'
  | Sum.inr (Sum.inr q'), q => q = Sum.inl q'

/-- A fault configuration: a Pauli (symplectic bits) at every location; only the bits on the
location's support act. -/
abbrev Config (d nr : ℕ) := Loc d nr → Qubit d → ZMod 2 × ZMod 2

open Classical in
/-- The Pauli inserted at location `ℓ` by the configuration `c`, as a frame. -/
noncomputable def faultAt {d nr : ℕ} (c : Config d nr) (ℓ : Loc d nr) : Frame d :=
  fun q => if InSupport ℓ q then c ℓ q else 0

/-- Faults at the ancilla operations of step `j` of round `t` (zero for `t ≥ nr`). -/
noncomputable def opFaults {d nr : ℕ} (c : Config d nr) (t : ℕ) (j : Fin 6) : Frame d :=
  fun q => if h : t < nr then ∑ f : Face d, faultAt c (Sum.inl (⟨t, h⟩, j, f)) q else 0

/-- Idle faults at step `j` of round `t` (zero for `t ≥ nr`). -/
noncomputable def idleFaults {d nr : ℕ} (c : Config d nr) (t : ℕ) (j : Fin 6) : Frame d :=
  fun q => if h : t < nr then ∑ q' : Qubit d, faultAt c (Sum.inr (Sum.inl (⟨t, h⟩, j, q'))) q
    else 0

/-- Reset of all measurement qubits: their frame is cleared. -/
def resetAncillas {d : ℕ} (fr : Frame d) : Frame d
  | Sum.inl q => fr (Sum.inl q)
  | Sum.inr _ => 0

/-- Frame after the reset step and the four CNOT steps of round `t`, starting from `fr0`. -/
noncomputable def frameAfterCnots {d nr : ℕ} (c : Config d nr) (t : ℕ) (fr0 : Frame d) : Frame d :=
  let f0 := resetAncillas fr0 + opFaults c t 0 + idleFaults c t 0
  let f1 := cnotLayer 0 f0 + opFaults c t 1 + idleFaults c t 1
  let f2 := cnotLayer 1 f1 + opFaults c t 2 + idleFaults c t 2
  let f3 := cnotLayer 2 f2 + opFaults c t 3 + idleFaults c t 3
  cnotLayer 3 f3 + opFaults c t 4 + idleFaults c t 4

/-- Frame just before the measurements of round `t` (measurement faults inserted). -/
noncomputable def preMeasFrame {d nr : ℕ} (c : Config d nr) (t : ℕ) (fr0 : Frame d) : Frame d :=
  frameAfterCnots c t fr0 + opFaults c t 5

/-- Frame at the start of round `t` (the logical `|0⟩_L` is prepared noiselessly: zero frame). -/
noncomputable def roundStartFrame {d nr : ℕ} (c : Config d nr) : ℕ → Frame d
  | 0 => 0
  | t + 1 => preMeasFrame c t (roundStartFrame c t) + idleFaults c t 5

/-- Flip `m_{f,t}` of the measurement outcome of face `f` in round `t` (0-based): the `z` bit of
an X-face ancilla (X-basis measurement) or the `x` bit of a Z-face ancilla (Z-basis measurement). -/
noncomputable def measFlip {d nr : ℕ} (c : Config d nr) (f : Face d) (t : ℕ) : ZMod 2 :=
  if f.IsX then (preMeasFrame c t (roundStartFrame c t) (Sum.inr f)).2
  else (preMeasFrame c t (roundStartFrame c t) (Sum.inr f)).1

/-- Flip of the final Z-basis readout of data qubit `q` after the last round. -/
noncomputable def finalFlip {d nr : ℕ} (c : Config d nr) (q : DataQ d) : ZMod 2 :=
  (roundStartFrame c nr (Sum.inl q) + faultAt c (Sum.inr (Sum.inr q)) (Sum.inl q)).1

open Classical in
/-- Flip of the logical `Z` outcome: parity of the final readout along the logical-`Z`
representative on the column `x = 0`. -/
noncomputable def obsFlip {d nr : ℕ} (c : Config d nr) : ZMod 2 :=
  ∑ q ∈ Finset.univ.filter (fun q : DataQ d => q.1.val = 0), finalFlip c q

/-! ### Detectors and the detector graph (p. 3) -/

/-- Detectors of the window: a face `f` (of either type) and a time index `i ∈ {0, …, nr}`. -/
abbrev Det (d nr : ℕ) := Face d × Fin (nr + 1)

open Classical in
/-- Detector flip `m̂_{f,i}`: `m_{f,i-1} ⊕ m_{f,i}` for `0 < i < nr` (parity of consecutive
outcomes of the same stabilizer generator, p. 3); for a Z face also `m_{f,0}` at `i = 0` (the
first outcome is deterministic for the memory of `|0⟩_L`) and, at `i = nr`, the final-readout
detector (parity of its final data outcomes `⊕ m_{f,nr-1}`). An X face has no detector at `i = 0`
(its first outcome is random) and none at `i = nr` (no X-basis readout): value `0`, an isolated
vertex. -/
noncomputable def detFlip {d nr : ℕ} (c : Config d nr) (v : Det d nr) : ZMod 2 :=
  let f := v.1
  let i := v.2.val
  if i < nr then
    (if i = 0 then (if f.IsX then 0 else measFlip c f 0) else measFlip c f (i - 1) + measFlip c f i)
  else if f.IsX then 0
  else (∑ q ∈ Finset.univ.filter (fun q : DataQ d => f.Contains q), finalFlip c q) +
    (if nr = 0 then 0 else measFlip c f (nr - 1))

/-- The set of detectors flipped by a configuration. -/
def flipSet {d nr : ℕ} (c : Config d nr) : Set (Det d nr) := {v | detFlip c v ≠ 0}

open Classical in
/-- The configuration with the single fault `P` at location `ℓ`. -/
noncomputable def singleFault {d nr : ℕ} (ℓ : Loc d nr) (P : Qubit d → ZMod 2 × ZMod 2) :
    Config d nr :=
  fun ℓ' => if ℓ' = ℓ then P else 0

/-- `P` is an `X` error (all `z` bits zero) or a `Z` error (all `x` bits zero). -/
def IsXorZ {d : ℕ} (P : Qubit d → ZMod 2 × ZMod 2) : Prop :=
  (∀ q, (P q).2 = 0) ∨ (∀ q, (P q).1 = 0)

/-- Vertices of the detector graph: detectors (`Sum.inl`) and boundary vertices (`Sum.inr v`,
the boundary vertex attached to detector `v`). -/
abbrev SVert (d nr : ℕ) := Det d nr ⊕ Det d nr

/-- The single `X`- or `Z`-error `P` at `ℓ` realizes the edge `e` (p. 3): it activates exactly the
two detectors of `e`, or exactly the detector `u` of a boundary edge `s(u, u_bd)`. -/
def FaultRealizes {d nr : ℕ} (ℓ : Loc d nr) (P : Qubit d → ZMod 2 × ZMod 2)
    (e : Sym2 (SVert d nr)) : Prop :=
  IsXorZ P ∧
    ((∃ u v : Det d nr, u ≠ v ∧ e = s(Sum.inl u, Sum.inl v) ∧ flipSet (singleFault ℓ P) = {u, v}) ∨
      (∃ u : Det d nr, e = s(Sum.inl u, Sum.inr u) ∧ flipSet (singleFault ℓ P) = {u}))

/-- The detector graph `G = (V, E)` (p. 3) of the distance-`d` rotated surface code with `nr`
rounds of syndrome extraction: an edge between two detectors for each `X` or `Z` error activating
both, and an edge from a detector to its boundary vertex for each `X` or `Z` error activating it
alone. -/
def surfGraph (d nr : ℕ) : SimpleGraph (SVert d nr) :=
  SimpleGraph.fromEdgeSet {e | ∃ (ℓ : Loc d nr) (P : Qubit d → ZMod 2 × ZMod 2), FaultRealizes ℓ P e}

/-- Boundary vertices `V_bd` of the detector graph. -/
def surfBd (d nr : ℕ) : Set (SVert d nr) := Set.range Sum.inr

/-- Observable bit of an edge: some fault realizing it flips the logical `Z` outcome. -/
def surfEdgeObs {d nr : ℕ} (e : Sym2 (SVert d nr)) : Prop :=
  ∃ (ℓ : Loc d nr) (P : Qubit d → ZMod 2 × ZMod 2), FaultRealizes ℓ P e ∧ obsFlip (singleFault ℓ P) ≠ 0

/-- The weighted detector graph of the window: the detector graph `surfGraph d nr`, the edge
weights `w` (p. 4: `w(e) = -log q_e` rescaled to even integers; any weight function here) and the
boundary vertices. -/
def surfW (d nr : ℕ) (w : Sym2 (SVert d nr) → ℝ) : WGraph (SVert d nr) :=
  ⟨surfGraph d nr, w, surfBd d nr⟩

/-- Even positive integer weights bounded by `Wb`: every edge weight is `2m` with
`1 ≤ m` and `2m ≤ Wb` (p. 4 scaling; `Wb` is the largest scaled weight). -/
def SurfWeights (d nr Wb : ℕ) (w : Sym2 (SVert d nr) → ℝ) : Prop :=
  ∀ e ∈ (surfGraph d nr).edgeSet, ∃ m : ℕ, 1 ≤ m ∧ 2 * m ≤ Wb ∧ w e = 2 * (m : ℝ)

end ParSparseBlossom


