-- Prove2me | Definitions.hex_62.hex_ec.Def_ChainMapHierarchy_ToricCodes
-- name    : ChainMapHierarchy_ToricCodes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:36.373477+00:00
-- url     : https://prove2.me/theorems/62ec8627-7ace-5e2e-a5d2-504230c5e901
-- title:
--   The Ising, toric, 3D toric, plaquette Ising, ALP and 3ALP codes, their logical bases, blocks of codes, and the Clifford group
-- statement:
--   * The Ising complex $I_\bullet$: edges $e_i$ (degree 1), vertices $v_i$ (degree 0), $\partial e_i=v_i+v_{i+1}$ mod $d$ (Eqs. (128)-(130)); $I^\bullet$ has $I^0$ in degree $0$ and $I^1$ in degree $-1$ (Eq. (132)).
--   * $TC=I_x\otimes I^y$ (Eq. (127)) with logical $\bar X$ representatives $L^x=l^1_x\otimes l_{y1}$, $L^y=l^0_x\otimes l_{y0}$ dual to $L_x=l_{x1}\otimes l^1_y$, $L_y=l_{x0}\otimes l^0_y$ (Eq. (143)); $3TC=I_x\otimes I_y\otimes I^z$ (Eq. (175)) with logical qubits $x,y,z$ labeled by the direction of $\bar Z$ (Eqs. (176), (181)).
--   * The plaquette Ising complex $PI$ on the periodic $d_x\times d_y$ lattice, $\partial p_{ij}=v_{ij}+v_{(i+1)j}+v_{i(j+1)}+v_{(i+1)(j+1)}$ (Eq. (192)), with the bases $a^0_i$, $a_{0i}$, $a_{1i}$, $a^1_i$, $i\in(\mathbb Z_{d_x}\setminus\{0_x\})\cup\mathbb Z_{d_y}$ (Eqs. (194)-(196)); $ALP=PI_{xy}\otimes I^z$ with bases (199)-(200); $3ALP=PI_{x\tilde x}\otimes I_y\otimes I^z$ with basis (220) and its dual basis.
--   * $N$ blocks of a code, their joint code space and logical basis states; the Clifford group (unitaries normalizing the Pauli group up to phase, footnote 1); global phases; the gates listed in Section IV B 1 ($\bar S$, $\overline{CZ}$, $\overline{CNOT}$, global $\bar H\otimes\bar H$).
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Section IV B 2, IV C, IV D, IV E, Eqs. (127)-(143), (175), (190)-(200), (219)-(220), pp. 35-46

import Mathlib
import Definitions.hex_49.hex_96.Def_ChainMapHierarchy_CSSCode

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

/-!
# The Ising, toric, 3D toric, plaquette Ising, ALP and 3ALP codes; blocks of codes; Clifford group

arXiv:2609.02999v1, Section IV B 2 (Eqs. (127)-(143), pp. 35-37), Section IV C (Eq. (175),
p. 40, Eqs. (176), (181), p. 41), Section IV D (Eqs. (190)-(200), pp. 43-44), Section IV E
(Eqs. (219)-(220), p. 46), Lemma IV.1 (p. 35).

* `ising d` is `I_•` (Eqs. (128)-(130)): edges `e_i` in degree `1`, vertices `v_i` in degree `0`,
  `∂ e_i = v_i + v_{i+1}` (indices mod `d`); `(ising d).dual` is `I^•` with `I^0` in degree `0`
  and `I^1` in degree `-1` (Eq. (132)).
* `tc d = I_x ⊗ I^y` (Eq. (127)), `tc3 d = I_x ⊗ I_y ⊗ I^z` (Eq. (175)).
* `plaqIsing dx dy` is `PI_•` (Eqs. (191)-(192)) on the `dx × dy` periodic square lattice;
  `alp = PI_xy ⊗ I^z` (Eq. (190)) and `alp3 = PI_{x x̃} ⊗ I_y ⊗ I^z` (Eq. (219b)).
* Logical `X̄` representatives are the dual-basis cocycles of the printed homology bases:
  `L^x = l^1_x ⊗ l_{y1}`, `L^y = l^0_x ⊗ l_{y0}` for the toric code (p. 37); `L^x, L^y, L^z` for
  the 3D toric code; Eq. (200) for ALP; the dual basis of Eq. (220) for 3ALP.
-/

open BasedComplex

/-- The cyclic successor `i ↦ i + 1 mod d` on `Fin d`. -/
def cyc {d : ℕ} (i : Fin d) : Fin d := finRotate d i

/-- The Ising (repetition code) complex `I_•` of Eqs. (128)-(130): basis `e_i = inl i` (degree `1`)
and `v_i = inr i` (degree `0`), `∂ e_i = v_i + v_{i+1}`. -/
def ising (d : ℕ) : F2Complex where
  ι := Fin d ⊕ Fin d
  deg := Sum.elim (fun _ => 1) (fun _ => 0)
  bd := fun x y => match x, y with
    | Sum.inr v, Sum.inl e => (if v = e then 1 else 0) + (if v = cyc e then 1 else 0)
    | _, _ => 0

/-- The toric code complex `TC_• = I_{x•} ⊗ I^•_y` of Eq. (127) (components in degrees `1, 0, -1`,
Eq. (138)). -/
def tc (d : ℕ) : F2Complex := tensor (ising d) (ising d).dual

/-- The three-dimensional toric code complex `3TC_• = I_{x•} ⊗ I_{y•} ⊗ I^•_z` of Eq. (175). -/
def tc3 (d : ℕ) : F2Complex := tensor (tensor (ising d) (ising d)) (ising d).dual

/-- Indicator of the edge `e_0` of an Ising complex. -/
def isEdge0 {d : ℕ} : Fin d ⊕ Fin d → Prop
  | Sum.inl i => i.val = 0
  | Sum.inr _ => False

/-- Indicator of the vertex `v_0`. -/
def isVert0 {d : ℕ} : Fin d ⊕ Fin d → Prop
  | Sum.inl _ => False
  | Sum.inr i => i.val = 0

/-- Indicator of edges. -/
def isEdge {d : ℕ} : Fin d ⊕ Fin d → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

/-- Indicator of vertices. -/
def isVert {d : ℕ} : Fin d ⊕ Fin d → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

/-- The `0/1` value of a proposition. -/
def ind (P : Prop) : ZMod 2 := if P then 1 else 0

/-- The logical `X̄` representatives of the toric code (p. 37): `0 ↦ L^x = l^1_x ⊗ l_{y1}`
(the cochain `Σ_j (e_0 ⊗ e_j)`), `1 ↦ L^y = l^0_x ⊗ l_{y0}` (the cochain `Σ_i (v_i ⊗ v_0)`). The
logical qubits are labeled `x` (`0`) and `y` (`1`) by their `Z̄` logicals `L_x = l_{x1} ⊗ l^1_y`,
`L_y = l_{x0} ⊗ l^0_y` (Eq. (143)). -/
def tcXrep (d : ℕ) : Fin 2 → (tc d).ι → ZMod 2 :=
  ![fun p => ind (isEdge0 p.1 ∧ isEdge p.2), fun p => ind (isVert p.1 ∧ isVert0 p.2)]

/-- The logical `X̄` representatives of the 3D toric code: `x ↦ L^x = l^1_x ⊗ l^0_y ⊗ l_{z1}`,
`y ↦ L^y = l^0_x ⊗ l^1_y ⊗ l_{z1}`, `z ↦ L^z = l^0_x ⊗ l^0_y ⊗ l_{z0}`, dual to the `Z̄` basis
`L_x = l_{x1} ⊗ l_{y0} ⊗ l^1_z`, `L_y = l_{x0} ⊗ l_{y1} ⊗ l^1_z`, `L_z = l_{x0} ⊗ l_{y0} ⊗ l^0_z`
(Eqs. (176), (181)); logical qubits labeled `x, y, z` (`0, 1, 2`) by the direction of `Z̄`. -/
def tc3Xrep (d : ℕ) : Fin 3 → (tc3 d).ι → ZMod 2 :=
  ![fun p => ind (isEdge0 p.1.1 ∧ isVert p.1.2 ∧ isEdge p.2),
    fun p => ind (isVert p.1.1 ∧ isEdge0 p.1.2 ∧ isEdge p.2),
    fun p => ind (isVert p.1.1 ∧ isVert p.1.2 ∧ isVert0 p.2)]

/-- The plaquette Ising complex `PI_•` of Eqs. (191)-(192) on the periodic `dx × dy` lattice:
plaquettes `p_{ij} = inl (i, j)` (degree `1`), vertices `v_{ij} = inr (i, j)` (degree `0`),
`∂ p_{ij} = v_{ij} + v_{(i+1)j} + v_{i(j+1)} + v_{(i+1)(j+1)}`. -/
def plaqIsing (dx dy : ℕ) : F2Complex where
  ι := (Fin dx × Fin dy) ⊕ (Fin dx × Fin dy)
  deg := Sum.elim (fun _ => 1) (fun _ => 0)
  bd := fun x y => match x, y with
    | Sum.inr v, Sum.inl p =>
        ind (v = (p.1, p.2)) + ind (v = (cyc p.1, p.2)) + ind (v = (p.1, cyc p.2)) +
          ind (v = (cyc p.1, cyc p.2))
    | _, _ => 0

/-- The ALP code complex `ALP_• = PI_{xy•} ⊗ I^•_z` (Eq. (190)). -/
def alp (dx dy dz : ℕ) : F2Complex := tensor (plaqIsing dx dy) (ising dz).dual

/-- The 3ALP code complex `3ALP_• = PI_{x x̃•} ⊗ I_{y•} ⊗ I^•_z` (Eq. (219b)). -/
def alp3 (dx dx' dy dz : ℕ) : F2Complex :=
  tensor (tensor (plaqIsing dx dx') (ising dy)) (ising dz).dual

/-- The labels `i ∈ (Z_dx ∖ {0_x}) ∪ Z_dy` of the plaquette Ising logical basis (p. 43): a column
`i ∈ Z_dx`, `i ≠ 0_x` (fixed `x`), or a row `i ∈ Z_dy` (fixed `y`). -/
abbrev PIIdx (dx dy : ℕ) : Type := {i : Fin dx // i.val ≠ 0} ⊕ Fin dy

/-- The raw row/column labels `Z_dx ∪ Z_dy`, including the excluded column `0_x`. -/
abbrev PIRaw (dx dy : ℕ) : Type := Fin dx ⊕ Fin dy

/-- The successor `i ↦ i + 1` of a row/column label. -/
def rawSucc {dx dy : ℕ} : PIRaw dx dy → PIRaw dx dy
  | Sum.inl i => Sum.inl (cyc i)
  | Sum.inr i => Sum.inr (cyc i)

/-- A raw label is admissible (a basis label) unless it is the excluded column `0_x`. -/
def Admissible {dx dy : ℕ} : PIRaw dx dy → Prop
  | Sum.inl i => i.val ≠ 0
  | Sum.inr _ => True

/-- The basis label of an admissible raw label. -/
def toIdx {dx dy : ℕ} : (r : PIRaw dx dy) → Admissible r → PIIdx dx dy
  | Sum.inl i, h => Sum.inl ⟨i, h⟩
  | Sum.inr i, _ => Sum.inr i

/-- The cocycle `a^0_i` (Eq. (194)): the column `x = i` (`i ∈ Z_dx`) or the row `y = i`
(`i ∈ Z_dy`) of vertices. -/
def piA0 {dx dy : ℕ} : PIIdx dx dy → (plaqIsing dx dy).ι → ZMod 2
  | Sum.inl i, Sum.inr v => ind (v.1 = i.1)
  | Sum.inr i, Sum.inr v => ind (v.2 = i)
  | _, Sum.inl _ => 0

/-- The cohomology representative `a^1_i` of `H^1(PI)` (p. 43): `[p_{0_x i}]` for `i ∈ Z_dy` and
`[p_{0_x 0_y} + p_{i 0_y}]` for `i ∈ Z_dx ∖ {0_x}`. -/
def piA1 {dx dy : ℕ} : PIIdx dx dy → (plaqIsing dx dy).ι → ZMod 2
  | Sum.inr i, Sum.inl p => ind (p.1.val = 0 ∧ p.2 = i)
  | Sum.inl i, Sum.inl p => ind (p.2.val = 0 ∧ (p.1.val = 0 ∨ p.1 = i.1))
  | _, Sum.inr _ => 0

/-- The logical `X̄` representatives of ALP (Eq. (200)): `(i, 0) ↦ A^{xy}_i = a^1_i ⊗ l_{z1}`,
`(i, 1) ↦ A^z_i = a^0_i ⊗ l_{z0}`, dual to the `Z̄` basis `A^{xy}_i = a_{1i} ⊗ l^1_z`,
`A^z_i = a_{0i} ⊗ l^0_z` of Eq. (199). -/
def alpXrep (dx dy dz : ℕ) : PIIdx dx dy × Fin 2 → (alp dx dy dz).ι → ZMod 2 :=
  fun q p => if q.2 = 0 then piA1 q.1 p.1 * ind (isEdge p.2) else piA0 q.1 p.1 * ind (isVert0 p.2)

/-- The logical `X̄` representatives of 3ALP, the dual basis of Eq. (220):
`(i, x) ↦ a^1_i ⊗ l^0_y ⊗ l_{z1}`, `(i, y) ↦ a^0_i ⊗ l^1_y ⊗ l_{z1}`,
`(i, z) ↦ a^0_i ⊗ l^0_y ⊗ l_{z0}` (dual to `B^x_i = a_{1i} ⊗ l_{0y} ⊗ l^1_z`,
`B^y_i = a_{0i} ⊗ l_{1y} ⊗ l^1_z`, `B^z_i = a_{0i} ⊗ l_{0y} ⊗ l^0_z`). -/
def alp3Xrep (dx dx' dy dz : ℕ) : PIIdx dx dx' × Fin 3 → (alp3 dx dx' dy dz).ι → ZMod 2 :=
  fun q p =>
    if q.2 = 0 then piA1 q.1 p.1.1 * ind (isVert p.1.2) * ind (isEdge p.2)
    else if q.2 = 1 then piA0 q.1 p.1.1 * ind (isEdge0 p.1.2) * ind (isEdge p.2)
    else piA0 q.1 p.1.1 * ind (isVert p.1.2) * ind (isVert0 p.2)

/-- A vector on the qubits of block `b`, extended by zero to `N` blocks. -/
def embedB {C : F2Complex} {N : ℕ} (b : Fin N) (u : C.Qubit → ZMod 2) : Fin N × C.Qubit → ZMod 2 :=
  fun p => if p.1 = b then u p.2 else 0

/-- The joint code space of `N` blocks of the code of `C`. -/
def blockCodeSpace (C : F2Complex) (N : ℕ) : Submodule ℂ (State (Fin N × C.Qubit)) :=
  codeSpaceOf (⋃ b, embedB b '' C.zChecks) (⋃ b, embedB b '' C.xChecks)

/-- The logical basis states of `N` blocks of the code of `C` for logical `X̄` representatives
`xrep` (labels `K`): `|s̄⟩` has amplitude `1` on the configurations whose block `b` lies in
`Σ_α s_{b,α} xrep α + im d_0`, and `0` elsewhere. -/
def blockLogState (C : F2Complex) {K : Type} [Fintype K] (xrep : K → C.ι → ZMod 2) (N : ℕ)
    (s : Cfg (Fin N × K)) : State (Fin N × C.Qubit) :=
  fun y => ∏ b, if C.ofQ (fun q => y (b, q)) - ∑ α, s (b, α) • xrep α ∈ C.coboundaries 0 then 1 else 0

/-- The Clifford group on the qubits `L`: the unitaries normalizing the Pauli group (Paulis up to
phase), footnote 1. -/
def cliffordGroup (L : Type) [Fintype L] : Set (Op L) :=
  {U | U ∈ unitary (Op L) ∧ ∀ a b : L → ZMod 2, ∃ (a' b' : L → ZMod 2) (c : ℂ),
    U * (xOp a * zOp b) * Uᴴ = c • (xOp a' * zOp b')}

/-- Global phases `c · 1`, `|c| = 1`. -/
def phaseScalars (L : Type) [Fintype L] : Set (Op L) := {U | ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • 1}

/-- The logical gates listed in Section IV B 1 for `N` blocks of the toric code, on the `2N`
logical qubits `(b, x)`, `(b, y)`: `S̄` on any qubit, `CZ̄` and `CNOT̄` on any pair of distinct
qubits, and the global `H̄ ⊗ H̄` of each block. -/
def tcListedGates (N : ℕ) : Set (Op (Fin N × Fin 2)) :=
  {U | (∃ q, U = sOp q) ∨ (∃ q q', q ≠ q' ∧ U = czOp q q') ∨ (∃ q q', q ≠ q' ∧ U = cnotOp q q') ∨
    (∃ b, U = hOp (b, 0) * hOp (b, 1))}

end ChainMapHierarchy


