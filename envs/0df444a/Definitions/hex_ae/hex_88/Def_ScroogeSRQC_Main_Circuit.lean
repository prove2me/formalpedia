-- Prove2me | Definitions.hex_ae.hex_88.Def_ScroogeSRQC_Main_Circuit
-- name    : ScroogeSRQC_Main_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:43.297953+00:00
-- url     : https://prove2.me/theorems/ae8810f7-d0d3-501c-b5db-d464d915b77c
-- title:
--   The $\sqrt n\times\sqrt n$ grid, the 2D brickwork architecture, Haar and Clifford gate laws, lightcones
-- statement:
--   The $n=m^2$ qubits sit on the $m\times m$ grid, indexed by (row, column).
--
--   1. **Geometry.** $\mathrm{dist}(X,Y)$ is the length of a shortest grid path (the minimum $L^1$ distance) between a qubit of $X$ and a qubit of $Y$; $|\partial X|$ is the number of qubits of $X$ having a grid neighbour outside $X$; "$C$ contains an $l\times l$ square" means that some block of $l$ consecutive rows and $l$ consecutive columns lies in $C$.
--   2. **Brickwork architecture (Fig. 7).** Layer $t=1,2,3,4$ applies two-qubit gates to the pairs (1) horizontally adjacent qubits in columns $(c,c+1)$ with $c$ even, (2) the same with $c$ odd, (3) vertically adjacent qubits in rows $(r,r+1)$ with $r$ even, (4) the same with $r$ odd (0-indexed); layer $t+4$ repeats layer $t$. A depth-$d$ circuit is $U=L_d\cdots L_1$, its output state is $U|0^n\rangle$ and its **output distribution** is $p(x)=|\langle x|U|0^n\rangle|^2$.
--   3. **Gate laws.** In the Haar version every gate is an independent Haar-random element of $U(4)$ (the published normalized Haar measure `haarU`). In the Clifford version every gate is an independent uniformly random two-qubit Clifford unitary, represented by the uniform distribution on Clifford unitaries with a canonical global phase (first nonzero entry positive real).
--   4. **Lightcones.** A gate lies in the **backward lightcone** of a set $S$ of output qubits if some qubit of $S$ is reachable from it along the circuit. $U_{AB}$ is the product of the gates in the backward lightcone of $A\cup B$ and $U_C$ the product of the remaining gates, $U=U_CU_{AB}$.
--
--   These are the circuits of the Scrooge Hypothesis, Lemma 1, Claim 1 and Appendix C 3.
--
--   **Formalization Note** Qubits are 0-indexed pairs; a two-qubit gate acts on the register $\{0,1\}$ (qubit 0 the anchor, qubit 1 its partner). A random circuit carries a gate for every (layer, anchor) pair; pairs without a partner carry no gate. $\mathrm{dist}$ is $0$ when one of the sets is empty.
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, PDF p. 2 (brickwork SRQCs, lightcones), p. 3 ($|\partial X|$, $\mathrm{dist}$, $l_C\times l_C$ square), p. 40 Fig. 7 (gate patterns), p. 47 (L1 distance)

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer

/-!
# The 2D grid, the brickwork architecture, gate laws and lightcones

Liu, McGinley, Schuster, Gosset, arXiv:2608.12255v1: PDF p. 2 (2D brickwork SRQCs, lightcones,
output distribution `p(x) = |⟨x|U|0^n⟩|²`), PDF p. 3 (`|X|`, `|∂X|`, `dist(X,Y)`, "`C` contains an
`l_C × l_C` square"), PDF p. 40 Fig. 7 (the four gate patterns, repeating with period four),
PDF p. 47 (`dist` is the minimum L1 distance on the grid).

The `√n × √n` grid has side `m` (so `n = m²`); a qubit is a pair `(row, column)` in
`Fin m × Fin m` (0-indexed). A two-qubit gate is a `4 × 4` unitary on the register `Fin 2`
(qubit `0` is the gate's anchor, qubit `1` its partner).
-/

noncomputable section

namespace ScroogeSRQC.Main

open Matrix MeasureTheory
open QAdvFew.PoQOracle.Supplement

/-- The qubits of the `m × m` grid, `(row, column)`. -/
abbrev GQ (m : ℕ) := Fin m × Fin m

/-! ## Geometry -/

/-- The L1 (grid path) distance between two qubits. -/
def gridDist {m : ℕ} (p q : GQ m) : ℕ :=
  Int.natAbs ((p.1 : ℤ) - q.1) + Int.natAbs ((p.2 : ℤ) - q.2)

/-- `dist(X, Y)`: the length of a shortest grid path between a qubit of `X` and a qubit of `Y`
(PDF p. 3; PDF p. 47: the minimum L1 distance). It is `0` if `X` or `Y` is empty. -/
def setDist {m : ℕ} (X Y : Finset (GQ m)) : ℕ :=
  sInf {d | ∃ x ∈ X, ∃ y ∈ Y, d = gridDist x y}

/-- The boundary `∂X` of a set of qubits: the qubits of `X` with a grid neighbour outside `X`;
`|∂X|` is "the number of qubits on the boundary of `X`" (PDF p. 3). -/
def bdry {m : ℕ} (X : Finset (GQ m)) : Finset (GQ m) :=
  X.filter (fun x => ∃ y : GQ m, gridDist x y = 1 ∧ y ∉ X)

/-- `X` contains an `l × l` square of qubits: `l` consecutive rows times `l` consecutive columns
(PDF p. 3). -/
def ContainsSquare {m : ℕ} (X : Finset (GQ m)) (l : ℕ) : Prop :=
  ∃ r0 c0 : ℕ, r0 + l ≤ m ∧ c0 + l ≤ m ∧
    ∀ q : GQ m, r0 ≤ (q.1 : ℕ) → (q.1 : ℕ) < r0 + l → c0 ≤ (q.2 : ℕ) → (q.2 : ℕ) < c0 + l → q ∈ X

/-! ## The brickwork architecture (Fig. 7, PDF p. 40) -/

/-- The partner of the anchor qubit `a` in layer `t` (0-indexed), if `a` anchors a gate there.
Layer `t` uses pattern `t mod 4`: (0) horizontal pairs of columns `(c, c+1)` with `c` even,
(1) horizontal pairs with `c` odd, (2) vertical pairs of rows `(r, r+1)` with `r` even,
(3) vertical pairs with `r` odd (Fig. 7: the four panels are layers one to four; layer five
repeats layer one). -/
def partner (m t : ℕ) (a : GQ m) : Option (GQ m) :=
  if t % 4 = 0 then
    (if h : (a.2 : ℕ) % 2 = 0 ∧ (a.2 : ℕ) + 1 < m then some (a.1, ⟨(a.2 : ℕ) + 1, h.2⟩) else none)
  else if t % 4 = 1 then
    (if h : (a.2 : ℕ) % 2 = 1 ∧ (a.2 : ℕ) + 1 < m then some (a.1, ⟨(a.2 : ℕ) + 1, h.2⟩) else none)
  else if t % 4 = 2 then
    (if h : (a.1 : ℕ) % 2 = 0 ∧ (a.1 : ℕ) + 1 < m then some (⟨(a.1 : ℕ) + 1, h.2⟩, a.2) else none)
  else
    (if h : (a.1 : ℕ) % 2 = 1 ∧ (a.1 : ℕ) + 1 < m then some (⟨(a.1 : ℕ) + 1, h.2⟩, a.2) else none)

/-- The qubits acted on by the gate anchored at `a` in layer `t` (empty if there is none). -/
def gateQubits (m t : ℕ) (a : GQ m) : Finset (GQ m) :=
  match partner m t a with
  | some b => {a, b}
  | none => ∅

/-- Index of a (potential) gate of a depth-`d` circuit: a layer and an anchor qubit. Indices whose
anchor has no partner in that layer carry no gate. -/
abbrev GateIdx (m d : ℕ) := Fin d × GQ m

/-- A two-qubit gate: a unitary on the two-qubit register `Fin 2`. -/
abbrev Gate2 := Matrix.unitaryGroup (Fin 2 → Bool) ℂ

/-- An assignment of a two-qubit gate to every gate index of a depth-`d` brickwork circuit. -/
abbrev Gates (m d : ℕ) := GateIdx m d → Gate2

/-- The two-qubit operator `G` acting on the qubits `a` (gate qubit `0`) and `b` (gate qubit `1`)
of the grid, tensored with the identity elsewhere. -/
def embed2 {m : ℕ} (G : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (a b : GQ m) :
    Matrix (GQ m → Bool) (GQ m → Bool) ℂ :=
  fun x y => if (∀ q, q ≠ a → q ≠ b → x q = y q) then G ![x a, x b] ![y a, y b] else 0

/-- The operator of the gate with index `i` (the identity if the index carries no gate). -/
def gateOp {m d : ℕ} (g : Gates m d) (i : GateIdx m d) : Matrix (GQ m → Bool) (GQ m → Bool) ℂ :=
  match partner m i.1 i.2 with
  | some b => embed2 (g i : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) i.2 b
  | none => 1

/-- The operator of layer `t`: the product of its (disjoint, commuting) gates. -/
def layerOp {m d : ℕ} (g : Gates m d) (t : Fin d) : Matrix (GQ m → Bool) (GQ m → Bool) ℂ :=
  ((Finset.univ : Finset (GQ m)).toList.map (fun a => gateOp g (t, a))).prod

/-- The depth-`d` 2D brickwork circuit `U = L_d ⋯ L_1` with gates `g`. -/
def circuitU {m d : ℕ} (g : Gates m d) : Matrix (GQ m → Bool) (GQ m → Bool) ℂ :=
  ((List.finRange d).map (fun t => layerOp g t)).reverse.prod

/-- The output state `U|0^n⟩`. -/
def outState {m d : ℕ} (g : Gates m d) : (GQ m → Bool) → ℂ :=
  circuitU g *ᵥ ket (zeroAssign (GQ m))

/-- The output distribution `p(x) = |⟨x|U|0^n⟩|²` (PDF p. 2). -/
def outProb {m d : ℕ} (g : Gates m d) : (GQ m → Bool) → ℝ :=
  vecDist (outState g)

/-! ## Gate laws and the random circuit -/

/-- **Haar-random two-qubit gates**: the normalized Haar measure on `U(4)` (published
`QAdvFew_PoQOracle_Supplement_haarU`). -/
def haarGateLaw : Measure Gate2 := haarU (Fin 2 → Bool)

/-- An order key for the two-qubit basis states and for matrix entries (used only to fix the
global phase of a Clifford gate). -/
def basisKey2 (x : Fin 2 → Bool) : ℕ := 2 * (x 0).toNat + (x 1).toNat

/-- The first nonzero entry of `U` (in the order of `basisKey2` on rows, then columns) is a
positive real: a canonical choice of global phase. -/
def CanonPhase (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) : Prop :=
  ∃ i j, U i j ≠ 0 ∧ (U i j).im = 0 ∧ 0 < (U i j).re ∧
    ∀ i' j', 4 * basisKey2 i' + basisKey2 j' < 4 * basisKey2 i + basisKey2 j → U i' j' = 0

/-- The two-qubit Clifford gates with canonical global phase: one representative of each
two-qubit Clifford operation (a finite set). -/
def cliffordGateSet : Set Gate2 :=
  {U | IsClifford (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ∧
    CanonPhase (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)}

/-- **Uniformly random two-qubit Clifford gates**: the uniform distribution on
`cliffordGateSet` (a uniformly random two-qubit Clifford unitary up to its irrelevant global
phase). -/
def cliffordGateLaw : Measure Gate2 := ProbabilityTheory.uniformOn cliffordGateSet

/-- The law of a depth-`d` brickwork circuit whose gates are independent with law `ν`. -/
def circuitLaw (m d : ℕ) (ν : Measure Gate2) : Measure (Gates m d) :=
  Measure.pi (fun _ => ν)

/-! ## Lightcones (PDF p. 2) -/

/-- `coneAux S d s`: the qubits whose wires, just before the last `s` layers of a depth-`d`
circuit (i.e. between layers `d-1-s` and `d-s`, 0-indexed), can influence the output qubits `S`.
Going one layer further back adds the qubits of every gate of that layer touching the set. -/
def coneAux {m : ℕ} (S : Finset (GQ m)) (d : ℕ) : ℕ → Finset (GQ m)
  | 0 => S
  | s + 1 =>
      let T := coneAux S d s
      T ∪ ((Finset.univ.filter (fun a => (gateQubits m (d - 1 - s) a ∩ T).Nonempty)).biUnion
        (gateQubits m (d - 1 - s)))

/-- The gate `i` lies in the **backward lightcone** of the output qubits `S`: some output qubit of
`S` is reachable from the gate along the circuit. -/
def InLightcone {m d : ℕ} (S : Finset (GQ m)) (i : GateIdx m d) : Prop :=
  (gateQubits m i.1 i.2 ∩ coneAux S d (d - 1 - i.1)).Nonempty

/-- The gates of `g` in the backward lightcone of `S` (forming `U_S`), with the remaining gates
taken from `h` (forming the complementary circuit). -/
def mergeGates {m d : ℕ} (S : Finset (GQ m)) (g h : Gates m d) : Gates m d := by
  classical
  exact fun i => if InLightcone S i then g i else h i

end ScroogeSRQC.Main


